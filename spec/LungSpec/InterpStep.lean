import LungSpec.InterpRun
import LungSpec.Provenance
import LungSpec.CallNumbers
import LungSpec.SpendCall
import LungSpec.SpendRun
import LungSpec.OutcomeEnd
import LungSpec.SessionRound
import LungSpec.ProcProgress
import LungSpec.PyStrike
import LungSpec.InboxFiles
import LungSpec.VerifierRead
import LungSpec.ToolPorts
/-! # LungSpec.InterpStep: the interpreter's step decisions and monadic handler orchestration (decision 0043, slice: `Lung.Interp`)

`Lung.Interp.drive` branched on a Bool inside the loop (`if stopped then pure () else ...`): whether the rest of a model call (the reminder and the events it produces) is
performed once the money's plan has been consulted. It also orchestrated `runGate`, `runCall`, `runBatch`, `poll`, and `moneyStep`. All of that is here, as total functions
and monadic orchestration over abstract effect callbacks; the interpreter supplies the I/O ports and performs nothing else.

* **Goes on** (`goesOn`): the rest of a call is performed exactly when the money did not stop the run (`goesOn_stopped`, `goesOn_free`, `goesOn_iff`).
* **Reported** (`reportedOf`): the typed fact that the run has ended is exactly that a report exists (`reportedOf_none`, `reportedOf_some`).
* **Gate** (`strikeM`, `runGateM`): without a jail, `strikeM` returns `InterpPlan.noJail` (`strikeM_none`); without a gate, `runGateM` returns `gateDone none none`
  (`runGateM_none`); with a gate, it checks `replyText`, prints `gatePlan.say`, stores any refusal feedback, and produces `gateDone verdict stored` (`runGateM_pass`, `runGateM_refuse`).
* **Call & batch** (`runCallM`, `runBatchLoopM`, `runBatchM`): `runCallM` pairs the tool's output with `c.id` via `InterpPlan.callDone` (`runCallM_id`); `runBatchLoopM`
  and `runBatchM` preserve order and length (`runBatchLoopM_length`, `runBatchM_nil`, `runBatchM_length`) and record `.batch wall per`.
* **Inbox poll** (`pollM`): without an inbox, `pollM` returns `[]` (`pollM_none`); with an inbox, it pumps member messages, acknowledges `InterpPlan.ackIds`,
  admits `Provenance.admitsE`, records `Provenance.admitIdsE`, and returns the flattened `pollEvent`s (`pollM_some_empty`).
* **Money step** (`moneyStepM`): when `spend = none`, or when `InterpRun.priced` is `none`, or when `InterpRun.stopOf` is `none`, `moneyStepM` returns `false` without
  ending the run (`moneyStepM_off`, `moneyStepM_unpriced`, `moneyStepM_continue`); when `stopOf step = some r`, it prints `SpendCall.stopSay r`, applies
  `System.endOutcome (SpendRun.stopOutcome r)`, and returns `true` (`moneyStepM_stop`).
* **End, reminder, and drive** (`applyEndM`, `remindM`, `afterCallM`, `actM`, `actsM`, `driveStepM`): `applyEndM` writes `entry` when present and sets `report` to `some text` (`applyEndM_none`, `applyEndM_some`);
  `remindM` returns `none` when `SessionRound.reminderStep` is `none` (`remindM_none`) and sets `r'`, appends `Outcome.reminderRecord`, prints `Outcome.reminderSay`, and stores `Outcome.reminderMessage` when `some r'` (`remindM_some`);
  `afterCallM` asks `remindM` when `InterpRun.reminderAsk evs` is `some` (`afterCallM_unasked`, `afterCallM_asked`); `actM` and `actsM` execute `HostAct` actions in order (`actsM_nil`, `actsM_cons`, `actM_record_no_crash`, `actM_callLlm_stopped`, `actM_callLlm_go`, `actM_runTools`, `actM_gate`, `actM_report`);
  `driveStepM` polls iff `HostDrive.polls h`, runs `hostStep p h fresh`, executes `actsM`, updates `reported` via `reportedOf`, and returns `some (h'.enqueue produced)` (`driveStepM_done`, `driveStepM_step`).

Not proved: that the `IO` callbacks supplied by `Lung.Interp` implement the contracts of `Lung.Verifier.check`, `Lung.Spend.afterReply`, `Lung.Store.put`, or `git`.
`scripts/test_core.sh`, `test_core_gate.sh`, `test_core_steer.sh` and `test_core_recover.sh` run the interpreter at the process boundary. -/
namespace LungSpec.InterpStep
open LungSpec LungSpec.System

/-- The rest of a model call (the one reminder, the events the call becomes) is performed exactly when the run was not stopped by its money. -/
def goesOn (stopped : Bool) : Bool := !stopped

theorem goesOn_stopped : goesOn true = false := rfl

theorem goesOn_free : goesOn false = true := rfl

/-- **The call goes on exactly when the run was not stopped.** -/
theorem goesOn_iff (stopped : Bool) : goesOn stopped = true ↔ stopped = false := by
  cases stopped <;> simp [goesOn]

/-- Non-vacuity: both answers occur. -/
example : goesOn false = true ∧ goesOn true = false := ⟨rfl, rfl⟩

/-- The run has ended exactly when a report exists (`HostDrive.firstReport`'s typed fact, read from the report cell). -/
def reportedOf {α : Type} (r : Option α) : Bool := r.isSome

theorem reportedOf_none {α : Type} : reportedOf (none : Option α) = false := rfl

theorem reportedOf_some {α : Type} (a : α) : reportedOf (some a) = true := rfl

/-- Non-vacuity: a report that exists is a run that ended. -/
example : reportedOf (some "done") = true := reportedOf_some "done"

/-! ## Gate orchestration -/

/-- Run a verify command in the jail if present, otherwise return `InterpPlan.noJail`. (Legacy fixed-cap form; kept until `Lung.Interp` switches to `strikeWatchedM`.) -/
def strikeM {m : Type → Type} [Monad m] {S : Type}
    (sandbox : Option S)
    (runStrike : S → String → m (Bool × String))
    (cmd : String) : m (Bool × String) :=
  match sandbox with
  | none => pure InterpPlan.noJail
  | some sb => runStrike sb (InterpPlan.gateCommand cmd)

/-- Run a `ProcProgress`-watched verify command in the jail (without `timeout=900`) if present, otherwise return `InterpPlan.noJail`. -/
def strikeWatchedM {m : Type → Type} [Monad m] {S : Type}
    (sandbox : Option S)
    (runStrike : S → String → m (Bool × String))
    (cmd : String) : m (Bool × String) :=
  match sandbox with
  | none => pure InterpPlan.noJail
  | some sb => runStrike sb (InterpPlan.gateWatchedCommand cmd)

/-- Monadic orchestration of `runGate`: without a gate config, returns `gateDone none none`;
otherwise reads the reply text, runs `check`, prints `plan.say`, stores any refusal feedback, and returns `gateDone verdict stored`. -/
def runGateM {m : Type → Type} [Monad m] {G : Type}
    (gate : Option G)
    (getStore : m (Array String))
    (check : G → String → m (Option String))
    (eprintln : String → m Unit)
    (storeExcerpt : String → m Payload)
    (reply : Payload) : m SEvent := do
  match gate with
  | none => pure (InterpPlan.gateDone none none)
  | some g =>
    let st ← getStore
    let text := InterpPlan.replyText st reply
    let verdict ← check g text
    let plan := InterpPlan.gatePlan verdict
    eprintln plan.say
    let stored ← plan.store.mapM storeExcerpt
    pure (InterpPlan.gateDone verdict stored)

/-- Without a sandbox, `strikeM` returns `InterpPlan.noJail` (`(false, ...)`). -/
theorem strikeM_none {m : Type → Type} [Monad m] {S : Type}
    (runStrike : S → String → m (Bool × String)) (cmd : String) :
    strikeM (none : Option S) runStrike cmd = pure InterpPlan.noJail := rfl

/-- With a sandbox, `strikeM` runs `InterpPlan.gateCommand cmd` in it. -/
theorem strikeM_some {m : Type → Type} [Monad m] {S : Type}
    (sb : S) (runStrike : S → String → m (Bool × String)) (cmd : String) :
    strikeM (some sb) runStrike cmd = runStrike sb (InterpPlan.gateCommand cmd) := rfl

/-- Without a sandbox, `strikeWatchedM` returns `InterpPlan.noJail` (`(false, ...)`). -/
theorem strikeWatchedM_none {m : Type → Type} [Monad m] {S : Type}
    (runStrike : S → String → m (Bool × String)) (cmd : String) :
    strikeWatchedM (none : Option S) runStrike cmd = pure InterpPlan.noJail := rfl

/-- With a sandbox, `strikeWatchedM` runs `InterpPlan.gateWatchedCommand cmd` (no `timeout=900`) in it. -/
theorem strikeWatchedM_some {m : Type → Type} [Monad m] {S : Type}
    (sb : S) (runStrike : S → String → m (Bool × String)) (cmd : String) :
    strikeWatchedM (some sb) runStrike cmd = runStrike sb (InterpPlan.gateWatchedCommand cmd) := rfl

/-- Without a gate config, `runGateM` returns `InterpPlan.gateDone none none` (pass). -/
theorem runGateM_none {m : Type → Type} [Monad m] {G : Type}
    (getStore : m (Array String)) (check : G → String → m (Option String))
    (eprintln : String → m Unit) (storeExcerpt : String → m Payload) (reply : Payload) :
    runGateM (none : Option G) getStore check eprintln storeExcerpt reply = pure (InterpPlan.gateDone none none) := rfl

/-- With a gate config, when `check` passes (`none`), `runGateM` produces `InterpPlan.gateDone none none`. -/
theorem runGateM_pass {G : Type}
    (g : G) (getStore : Id (Array String)) (check : G → String → Id (Option String))
    (eprintln : String → Id Unit) (storeExcerpt : String → Id Payload) (reply : Payload)
    (hpass : check g (InterpPlan.replyText getStore reply) = none) :
    runGateM (some g) getStore check eprintln storeExcerpt reply = InterpPlan.gateDone none none := by
  simp [runGateM, bind, pure, hpass, InterpPlan.gatePlan, Option.mapM]

/-- With a gate config, when `check` refuses with `msg`, `runGateM` stores `msg` and returns `gateDone (some msg) (some (storeExcerpt msg))`. -/
theorem runGateM_refuse {G : Type}
    (g : G) (getStore : Id (Array String)) (check : G → String → Id (Option String))
    (eprintln : String → Id Unit) (storeExcerpt : String → Id Payload) (reply : Payload) (msg : String)
    (href : check g (InterpPlan.replyText getStore reply) = some msg) :
    runGateM (some g) getStore check eprintln storeExcerpt reply =
      InterpPlan.gateDone (some msg) (some (storeExcerpt msg)) := by
  simp [runGateM, bind, pure, href, InterpPlan.gatePlan, Option.mapM, Functor.map]

/-! ## Tool call & batch orchestration -/

/-- Whether the serialized `Stored.encodeToolResult` envelope fits within `admitCap` tokens. -/
def fitsToolEnvelope (callId : String) (admitCap : Nat) (s : String) : Bool :=
  (Stored.encodeToolResult callId s).utf8ByteSize ≤ Policy.bytesForTokens admitCap

/-- Fit a tool-output excerpt for `raw` (already stored in full at handle `h`) so that its
actual serialized `Stored.encodeToolResult` envelope fits within `admitCap` tokens, binary-searching
the `VbmContext.cutText` byte budget without arbitrary padding and retaining full `recall(h)`. -/
def fitToolEnvelope (callId tool : String) (admitCap : Nat) (h : Nat) (raw : String) : String :=
  let maxBytes := Policy.bytesForTokens admitCap
  let rec search (lo hi : Nat) (best : String) : Nat → String
    | 0 => best
    | fuel + 1 =>
      if lo > hi then best
      else
        let mid := (lo + hi) / 2
        let cand := VbmContext.cutText tool mid h raw
        if fitsToolEnvelope callId admitCap cand then
          search (mid + 1) hi cand fuel
        else if mid = 0 then
          best
        else
          search lo (mid - 1) best fuel
  let pointer := VbmContext.cutText tool 0 h raw
  if !fitsToolEnvelope callId admitCap pointer then
    let shortPtr := s!"[output omitted; handle {h}: recall({h}) reads it back]"
    if fitsToolEnvelope callId admitCap shortPtr then shortPtr else ""
  else
    search 0 maxBytes pointer (Nat.log2 maxBytes + 2)

theorem fitToolEnvelope_search_preserves_fit (callId tool : String) (admitCap h : Nat) (raw : String) :
    ∀ (fuel lo hi : Nat) (best : String),
      fitsToolEnvelope callId admitCap best = true →
      fitsToolEnvelope callId admitCap (fitToolEnvelope.search callId tool admitCap h raw lo hi best fuel) = true := by
  intro fuel
  induction fuel with
  | zero => intro lo hi best hb; exact hb
  | succ fuel ih =>
    intro lo hi best hb
    unfold fitToolEnvelope.search
    dsimp only
    split
    · exact hb
    · split
      · exact ih _ _ _ (by assumption)
      · split
        · exact hb
        · exact ih _ _ _ hb

/-- **Every fitted tool envelope fits `admitCap`** whenever the empty envelope itself fits `admitCap`. -/
theorem fitToolEnvelope_fits (callId tool : String) (admitCap h : Nat) (raw : String)
    (hempty : fitsToolEnvelope callId admitCap "" = true) :
    fitsToolEnvelope callId admitCap (fitToolEnvelope callId tool admitCap h raw) = true := by
  unfold fitToolEnvelope
  dsimp only
  split
  · split
    · assumption
    · exact hempty
  · rename_i hptr
    have hpt : fitsToolEnvelope callId admitCap (VbmContext.cutText tool 0 h raw) = true := by
      cases hc : fitsToolEnvelope callId admitCap (VbmContext.cutText tool 0 h raw) <;> simp_all
    exact fitToolEnvelope_search_preserves_fit callId tool admitCap h raw _ _ _ _ hpt

/-- Non-vacuity witness for `fitToolEnvelope_fits`: 5000 `"` characters whose raw excerpt overflows
`admitCap = 1000` after `Stored.encodeToolResult` escaping is fitted so the serialized envelope fits
`admitCap` while retaining the `handle 42` pointer. -/
example :
    let raw := String.ofList (List.replicate 5000 '"')
    let fitted := fitToolEnvelope "call_1" "python" 1000 42 raw
    fitsToolEnvelope "call_1" 1000 "" = true ∧
    fitsToolEnvelope "call_1" 1000 fitted = true ∧
    Policy.estimateTokens (Stored.encodeToolResult "call_1" fitted).utf8ByteSize ≤ 1000 := by
  native_decide

/-- Monadic orchestration of `runCall`: looks up the provider call and tool port, times the port execution,
excerpts and logs the output, fits the serialized `Stored.encodeToolResult` envelope within `admitCap`
(storing the full `text` under a recallable handle if JSON escaping pushed it over `admitCap`), stores
the encoded tool result, and returns `(callDone c ran payload, portName, ms)`. -/
def runCallM {m : Type → Type} [Monad m] {P : Type}
    (getCall : Nat → m Stored.Call)
    (getPort : Nat → P)
    (portName : P → String)
    (portRun : P → String → m (Bool × String))
    (monoNanosNow : m Nat)
    (excerpt : String → String → m String)
    (eprintln : String → m Unit)
    (put : String → m Payload)
    (admitCap : Nat)
    (c : ToolCall) : m (SEvent × String × Nat) := do
  let call ← getCall c.id
  let port := getPort (InterpPlan.toolSlot c.tool)
  let pname := portName port
  let t0 ← monoNanosNow
  let (ran, text) ← portRun port call.args
  let t1 ← monoNanosNow
  let ms := CallNumbers.ms t0 t1
  let msg₀ ← excerpt pname text
  let msg ←
    if fitsToolEnvelope call.id admitCap msg₀ then
      pure msg₀
    else
      let whole ← put text
      pure (fitToolEnvelope call.id pname admitCap whole.handle text)
  eprintln (InterpPlan.callLine pname c.id msg.length)
  let payload ← put (Stored.encodeToolResult call.id msg)
  pure (InterpPlan.callDone c ran payload, pname, ms)

/-- Structural recursion over a batch of tool calls, preserving order and collecting `(name, ms)` timings. -/
def runBatchLoopM {m : Type → Type} [Monad m]
    (runOne : ToolCall → m (SEvent × String × Nat))
    (batch : List ToolCall) : m (List SEvent × List (String × Nat)) :=
  match batch with
  | [] => pure ([], [])
  | c :: rest => do
    let (ev, name, ms) ← runOne c
    let (evs, per) ← runBatchLoopM runOne rest
    pure (ev :: evs, (name, ms) :: per)

/-- Monadic orchestration of `runBatch`: runs all calls in order, measures wall ms, records `.batch wall per`,
and returns the produced `SEvent` list. -/
def runBatchM {m : Type → Type} [Monad m]
    (runOne : ToolCall → m (SEvent × String × Nat))
    (monoNanosNow : m Nat)
    (recordTools : CallNumbers.Tools → m Unit)
    (batch : List ToolCall) : m (List SEvent) := do
  let t0 ← monoNanosNow
  let (out, per) ← runBatchLoopM runOne batch
  let t1 ← monoNanosNow
  let wall := CallNumbers.ms t0 t1
  recordTools (.batch wall per)
  pure out

/-- `runCallM` always produces a `.toolDone` event paired with `c.id`. -/
theorem runCallM_id {P : Type}
    (getCall : Nat → Id Stored.Call) (getPort : Nat → P) (portName : P → String)
    (portRun : P → String → Id (Bool × String)) (monoNanosNow : Id Nat)
    (excerpt : String → String → Id String) (eprintln : String → Id Unit)
    (put : String → Id Payload) (admitCap : Nat) (c : ToolCall) :
    ∃ h n o, (runCallM getCall getPort portName portRun monoNanosNow excerpt eprintln put admitCap c).1 =
      .toolDone ⟨c.id, o⟩ h n := by
  simp only [runCallM, bind, pure]
  split
  split <;> exact InterpPlan.callDone_id c _ _

/-- `runBatchLoopM` preserves the batch length in both outputs and timings. -/
theorem runBatchLoopM_length
    (runOne : ToolCall → Id (SEvent × String × Nat)) (batch : List ToolCall) :
    (runBatchLoopM runOne batch).1.length = batch.length ∧
      (runBatchLoopM runOne batch).2.length = batch.length := by
  induction batch with
  | nil => simp [runBatchLoopM, pure]
  | cons c rest ih =>
    simp only [runBatchLoopM, bind, pure, List.length_cons]
    exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- `runBatchM` on an empty batch returns `[]`. -/
theorem runBatchM_nil
    (runOne : ToolCall → Id (SEvent × String × Nat))
    (monoNanosNow : Id Nat)
    (recordTools : CallNumbers.Tools → Id Unit) :
    runBatchM runOne monoNanosNow recordTools [] = [] := by
  simp [runBatchM, runBatchLoopM, bind, pure]

/-- `runBatchM` preserves the batch length in the returned `SEvent` list. -/
theorem runBatchM_length
    (runOne : ToolCall → Id (SEvent × String × Nat))
    (monoNanosNow : Id Nat)
    (recordTools : CallNumbers.Tools → Id Unit)
    (batch : List ToolCall) :
    (runBatchM runOne monoNanosNow recordTools batch).length = batch.length := by
  simp only [runBatchM, bind, pure]
  exact (runBatchLoopM_length runOne batch).1

/-! ## Inbox poll orchestration -/

/-- Monadic orchestration of `poll`: without an inbox, returns `[]`; with an inbox, pumps member messages,
acknowledges already-seen ids (`InterpPlan.ackIds`), admits fresh items (`Provenance.admitsE`), records
`Provenance.admitIdsE`, and returns the flattened `InterpPlan.pollEvent`s. -/
def pollM {m : Type → Type} [Monad m] {I : Type}
    (inbox : Option I)
    (pump : m (List String))
    (monoNanosNow : m Nat)
    (pumpId : Nat → UInt64 → String)
    (sendInbox : I → String → String → m Unit)
    (listInbox : I → m (List (String × String)))
    (getSeen : m (List String))
    (ackInbox : I → String → m Unit)
    (excerptInbox : String → m String)
    (eprintln : String → m Unit)
    (put : String → m Payload)
    (admitCap : Nat)
    (addSeen : List String → m Unit) : m (List (SEvent × Option String)) := do
  match inbox with
  | none => pure []
  | some ib =>
    let msgs ← pump
    for m in msgs do
      let t ← monoNanosNow
      sendInbox ib (pumpId t (hash m)) (Provenance.memberText m)
    let items ← listInbox ib
    let seen ← getSeen
    for id in InterpPlan.ackIds seen (items.map (·.1)) do
      ackInbox ib id
    let admitted := Provenance.admitsE seen items
    let chunks ← admitted.mapM fun a => do
      let text ← excerptInbox a.note
      eprintln a.log
      let payload ← put text
      pure (InterpPlan.pollEvent admitCap a.toAdmit payload).toList
    addSeen (Provenance.admitIdsE seen items)
    pure chunks.flatten

/-- Without an inbox, `pollM` returns `[]`. -/
theorem pollM_none {m : Type → Type} [Monad m] {I : Type}
    (pump : m (List String)) (monoNanosNow : m Nat) (pumpId : Nat → UInt64 → String)
    (sendInbox : I → String → String → m Unit) (listInbox : I → m (List (String × String)))
    (getSeen : m (List String)) (ackInbox : I → String → m Unit)
    (excerptInbox : String → m String) (eprintln : String → m Unit) (put : String → m Payload)
    (admitCap : Nat) (addSeen : List String → m Unit) :
    pollM (none : Option I) pump monoNanosNow pumpId sendInbox listInbox getSeen ackInbox
      excerptInbox eprintln put admitCap addSeen = pure [] := rfl

/-- With an inbox and empty listing, `pollM` returns `[]`. -/
theorem pollM_some_empty {I : Type} (ib : I)
    (pump : Id (List String)) (monoNanosNow : Id Nat) (pumpId : Nat → UInt64 → String)
    (sendInbox : I → String → String → Id Unit) (listInbox : I → Id (List (String × String)))
    (getSeen : Id (List String)) (ackInbox : I → String → Id Unit)
    (excerptInbox : String → Id String) (eprintln : String → Id Unit) (put : String → Id Payload)
    (admitCap : Nat) (addSeen : List String → Id Unit)
    (hlist : listInbox ib = []) :
    pollM (some ib) pump monoNanosNow pumpId sendInbox listInbox getSeen ackInbox
      excerptInbox eprintln put admitCap addSeen = [] := by
  simp [pollM, bind, pure, hlist, Provenance.admitsE, Provenance.intakeE]

/-! ## Money step orchestration -/

/-- Monadic orchestration of `moneyStep`: when `spend` is `none`, or the call has no priced reply, or the
resulting step is not a stop, returns `false`; when `InterpRun.stopOf step = some r`, prints `SpendCall.stopSay r`,
applies `System.endOutcome (SpendRun.stopOutcome r)` to the current report, and returns `true`. -/
def moneyStepM {m : Type → Type} [Monad m] {U A C : Type}
    (spend : Option SpendRun.Settings)
    (getStats : m (Option U × Option A))
    (getRecent : m String)
    (getMoney : m C)
    (afterReply : Option SpendRun.Settings → C → String → String → Option Spend.Usage → Option A → m (C × Spend.Step))
    (usageOf : Option U → Option Spend.Usage)
    (setMoney : C → m Unit)
    (eprintln : String → m Unit)
    (getReport : m (Option String))
    (applyEnd : Option (Option Entry × String) → m Unit)
    (intent : String)
    (evs : List SEvent) : m Bool := do
  match spend with
  | none => pure false
  | some _ =>
    let (lastUsage, lastReported) ← getStats
    match InterpRun.priced evs lastUsage lastReported with
    | none => pure false
    | some (usage, reported) =>
      let recent ← getRecent
      let money ← getMoney
      let (ctx, step) ← afterReply spend money intent recent (usageOf usage) reported
      setMoney ctx
      match InterpRun.stopOf step with
      | none => pure false
      | some r =>
        eprintln (SpendCall.stopSay r)
        let rep ← getReport
        applyEnd (endOutcome (SpendRun.stopOutcome r) rep)
        pure true

/-- When `spend = none`, `moneyStepM` returns `false` without touching stats or money. -/
theorem moneyStepM_off {m : Type → Type} [Monad m] {U A C : Type}
    (getStats : m (Option U × Option A)) (getRecent : m String) (getMoney : m C)
    (afterReply : Option SpendRun.Settings → C → String → String → Option Spend.Usage → Option A → m (C × Spend.Step))
    (usageOf : Option U → Option Spend.Usage) (setMoney : C → m Unit) (eprintln : String → m Unit)
    (getReport : m (Option String)) (applyEnd : Option (Option Entry × String) → m Unit)
    (intent : String) (evs : List SEvent) :
    moneyStepM none getStats getRecent getMoney afterReply usageOf setMoney eprintln getReport applyEnd intent evs =
      pure false := rfl

/-- When the call events have no priced reply (`InterpRun.priced = none`), `moneyStepM` returns `false`. -/
theorem moneyStepM_unpriced {U A C : Type}
    (s : SpendRun.Settings) (getStats : Id (Option U × Option A)) (getRecent : Id String) (getMoney : Id C)
    (afterReply : Option SpendRun.Settings → C → String → String → Option Spend.Usage → Option A → Id (C × Spend.Step))
    (usageOf : Option U → Option Spend.Usage) (setMoney : C → Id Unit) (eprintln : String → Id Unit)
    (getReport : Id (Option String)) (applyEnd : Option (Option Entry × String) → Id Unit)
    (intent : String) (evs : List SEvent)
    (hunp : InterpRun.priced evs getStats.1 getStats.2 = none) :
    moneyStepM (some s) getStats getRecent getMoney afterReply usageOf setMoney eprintln getReport applyEnd intent evs =
      false := by
  unfold moneyStepM
  dsimp only [bind, pure, Id.run]
  rcases hst : getStats with ⟨lastUsage, lastReported⟩
  rw [hst] at hunp
  simp [hunp]

/-- When `afterReply` returns a non-stop step (`InterpRun.stopOf step = none`), `moneyStepM` returns `false`. -/
theorem moneyStepM_continue {U A C : Type}
    (s : SpendRun.Settings) (getStats : Id (Option U × Option A)) (getRecent : Id String) (getMoney : Id C)
    (afterReply : Option SpendRun.Settings → C → String → String → Option Spend.Usage → Option A → Id (C × Spend.Step))
    (usageOf : Option U → Option Spend.Usage) (setMoney : C → Id Unit) (eprintln : String → Id Unit)
    (getReport : Id (Option String)) (applyEnd : Option (Option Entry × String) → Id Unit)
    (intent : String) (evs : List SEvent)
    (usage : Option U) (reported : Option A)
    (hp : InterpRun.priced evs getStats.1 getStats.2 = some (usage, reported))
    (hcont : InterpRun.stopOf (afterReply (some s) getMoney intent getRecent (usageOf usage) reported).2 = none) :
    moneyStepM (some s) getStats getRecent getMoney afterReply usageOf setMoney eprintln getReport applyEnd intent evs =
      false := by
  unfold moneyStepM
  dsimp only [bind, pure, Id.run]
  rcases hst : getStats with ⟨lastUsage, lastReported⟩
  rw [hst] at hp
  simp only [hp]
  rcases har : afterReply (some s) getMoney intent getRecent (usageOf usage) reported with ⟨ctx, step⟩
  rw [har] at hcont
  simp [hcont]

/-- When `afterReply` returns `.stop r`, `moneyStepM` returns `true` (and applies `stopOutcome r`). -/
theorem moneyStepM_stop {U A C : Type}
    (s : SpendRun.Settings) (getStats : Id (Option U × Option A)) (getRecent : Id String) (getMoney : Id C)
    (afterReply : Option SpendRun.Settings → C → String → String → Option Spend.Usage → Option A → Id (C × Spend.Step))
    (usageOf : Option U → Option Spend.Usage) (setMoney : C → Id Unit) (eprintln : String → Id Unit)
    (getReport : Id (Option String)) (applyEnd : Option (Option Entry × String) → Id Unit)
    (intent : String) (evs : List SEvent)
    (usage : Option U) (reported : Option A) (r : Spend.StopReason)
    (hp : InterpRun.priced evs getStats.1 getStats.2 = some (usage, reported))
    (hstop : InterpRun.stopOf (afterReply (some s) getMoney intent getRecent (usageOf usage) reported).2 = some r) :
    moneyStepM (some s) getStats getRecent getMoney afterReply usageOf setMoney eprintln getReport applyEnd intent evs =
      true := by
  unfold moneyStepM
  dsimp only [bind, pure, Id.run]
  rcases hst : getStats with ⟨lastUsage, lastReported⟩
  rw [hst] at hp
  simp only [hp]
  rcases har : afterReply (some s) getMoney intent getRecent (usageOf usage) reported with ⟨ctx, step⟩
  rw [har] at hstop
  simp [hstop]

/-! ## End, reminder, and drive orchestration -/

/-- Monadic orchestration of `applyEnd`: when `r = some (entry, text)`, appends `entry` (if any) to the journal
and sets the report cell to `some text`; when `r = none`, does nothing. -/
def applyEndM {m : Type → Type} [Monad m]
    (appendJournal : Entry → m Unit)
    (setReport : Option String → m Unit)
    (r : Option (Option Entry × String)) : m Unit :=
  match r with
  | none => pure ()
  | some (entry, text) => do
    if let some en := entry then appendJournal en
    setReport (some text)

theorem applyEndM_none {m : Type → Type} [Monad m]
    (appendJournal : Entry → m Unit) (setReport : Option String → m Unit) :
    applyEndM appendJournal setReport none = pure () := rfl

theorem applyEndM_some (appendJournal : Entry → Id Unit) (setReport : Option String → Id Unit)
    (entry : Option Entry) (text : String) :
    applyEndM appendJournal setReport (some (entry, text)) =
      (do if let some en := entry then appendJournal en; setReport (some text)) := by
  cases entry <;> rfl

/-- Monadic orchestration of `remind`: asks `SessionRound.reminderStep`; if `none`, returns `none`;
if `some r'`, updates reminders, appends `Outcome.reminderRecord`, prints `Outcome.reminderSay`, and stores `Outcome.reminderMessage`. -/
def remindM {m : Type → Type} [Monad m]
    (outcomes replyEnds : Bool)
    (getReminders : m Outcome.Reminders)
    (getReported : m Bool)
    (setReminders : Outcome.Reminders → m Unit)
    (appendJournal : Entry → m Unit)
    (eprintln : String → m Unit)
    (storeReminder : String → m Payload)
    (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : m (Option Payload) := do
  let rem ← getReminders
  let rep ← getReported
  match SessionRound.reminderStep outcomes replyEnds rem req calls truncated rep with
  | none => pure none
  | some r' =>
    setReminders r'
    appendJournal Outcome.reminderRecord
    eprintln Outcome.reminderSay
    let p ← storeReminder Outcome.reminderMessage
    pure (some p)

theorem remindM_none (outcomes replyEnds : Bool)
    (getReminders : Id Outcome.Reminders) (getReported : Id Bool)
    (setReminders : Outcome.Reminders → Id Unit) (appendJournal : Entry → Id Unit)
    (eprintln : String → Id Unit) (storeReminder : String → Id Payload)
    (req : LlmReq) (calls : List ToolCall) (truncated : Bool)
    (hnone : SessionRound.reminderStep outcomes replyEnds getReminders req calls truncated getReported = none) :
    remindM outcomes replyEnds getReminders getReported setReminders appendJournal eprintln storeReminder req calls truncated =
      none := by
  unfold remindM
  dsimp only [bind, pure, Id.run]
  rw [hnone]

theorem remindM_some (outcomes replyEnds : Bool)
    (getReminders : Id Outcome.Reminders) (getReported : Id Bool)
    (setReminders : Outcome.Reminders → Id Unit) (appendJournal : Entry → Id Unit)
    (eprintln : String → Id Unit) (storeReminder : String → Id Payload)
    (req : LlmReq) (calls : List ToolCall) (truncated : Bool) (r' : Outcome.Reminders)
    (hsome : SessionRound.reminderStep outcomes replyEnds getReminders req calls truncated getReported = some r') :
    remindM outcomes replyEnds getReminders getReported setReminders appendJournal eprintln storeReminder req calls truncated =
      some (storeReminder Outcome.reminderMessage) := by
  unfold remindM
  dsimp only [bind, pure, Id.run]
  rw [hsome]

/-- Monadic orchestration of `afterCall`: asks `remind` when `InterpRun.reminderAsk evs` is `some (_, calls, cut)`,
then maps `evs` through `InterpRun.callProduced parent rem`. -/
def afterCallM {m : Type → Type} [Monad m]
    (remind : LlmReq → List ToolCall → Bool → m (Option Payload))
    (parent : ActorId)
    (req : LlmReq) (evs : List SEvent) : m (List (SEvent × Option String)) := do
  let rem ← match InterpRun.reminderAsk evs with
    | some (_, calls, cut) => remind req calls cut
    | none => pure none
  pure (InterpRun.callProduced parent rem evs)

theorem afterCallM_unasked (remind : LlmReq → List ToolCall → Bool → Id (Option Payload))
    (parent : ActorId) (req : LlmReq) (evs : List SEvent)
    (h : InterpRun.reminderAsk evs = none) :
    afterCallM remind parent req evs = evs.map (·, none) := by
  simp [afterCallM, bind, pure, h, InterpRun.callProduced_unasked]

theorem afterCallM_asked (remind : LlmReq → List ToolCall → Bool → Id (Option Payload))
    (parent : ActorId) (req : LlmReq) (ev : SEvent) (calls : List ToolCall) (cut : Bool) (evs : List SEvent)
    (h : InterpRun.reminderAsk evs = some (ev, calls, cut)) :
    afterCallM remind parent req evs = InterpRun.callProduced parent (remind req calls cut) evs := by
  simp [afterCallM, bind, pure, h]

/-- Abstract effect ports for one step of `drive`. -/
structure DrivePorts (m : Type → Type) where
  poll : m (List (SEvent × Option String))
  appendJournal : Entry → m Unit
  incPersisted : m Nat
  crashAfter : Option Nat
  die : Nat → m Unit
  ackInbox : String → m Unit
  getStop : m (Option VbmWork.Outcome)
  getReport : m (Option String)
  applyEnd : Option (Option Entry × String) → m Unit
  callModel : LlmReq → m (List SEvent)
  moneyStep : Host → List SEvent → m Bool
  afterCall : Host → LlmReq → List SEvent → m (List (SEvent × Option String))
  runBatch : List ToolCall → m (List SEvent)
  monoNanosNow : m Nat
  runGate : Payload → m SEvent
  noteGate : CallNumbers.Rec → m Unit
  addGateMs : Nat → m Unit
  getStore : m (Array String)
  setReported : Bool → m Unit
  replyEnds : Bool
  session : Bool
  outcomes : Bool

/-- Execute a single `HostAct`, returning any events produced for the host queue. -/
def actM {m : Type → Type} [Monad m] (ports : DrivePorts m) (h' : Host) : HostAct → m (List (SEvent × Option String))
  | .record ev src => do
    ports.appendJournal (HostDrive.recordEntry ev src)
    let n ← ports.incPersisted
    if HostDrive.crashesAt ports.crashAfter n then ports.die n
    pure []
  | .ack id => do
    ports.ackInbox id
    pure []
  | .callLlm req => do
    match ← ports.getStop with
    | some o =>
      let rep ← ports.getReport
      ports.applyEnd (endOutcome o rep)
      pure []
    | none =>
      let evs ← ports.callModel req
      let stopped ← ports.moneyStep h' evs
      if goesOn stopped then ports.afterCall h' req evs else pure []
  | .runTools b => do
    let evs ← ports.runBatch b
    pure (evs.map (·, none))
  | .gate reply => do
    let t0 ← ports.monoNanosNow
    let ev ← ports.runGate reply
    let t1 ← ports.monoNanosNow
    let ms := CallNumbers.ms t0 t1
    ports.noteGate (CallNumbers.gateRec ms)
    ports.addGateMs ms
    pure [(ev, none)]
  | .report p => do
    let st ← ports.getStore
    let rep ← ports.getReport
    ports.applyEnd (SessionRound.endReportV ports.replyEnds ports.session ports.outcomes st h'.turn.agent.req.final p rep)
    pure []

/-- Execute a list of `HostAct`s in order, concatenating all produced events. -/
def actsM {m : Type → Type} [Monad m] (ports : DrivePorts m) (h' : Host) : List HostAct → m (List (SEvent × Option String))
  | [] => pure []
  | a :: rest => do
    let p1 ← actM ports h' a
    let p2 ← actsM ports h' rest
    pure (p1 ++ p2)

/-- One iteration of `drive`: conditionally polls inbox, steps `hostStep`, executes `actsM`, updates `reported`,
and returns `some (h'.enqueue produced)` or `none` at quiescence. -/
def driveStepM {m : Type → Type} [Monad m] (ports : DrivePorts m) (p : Profile) (h : Host) : m (Option Host) := do
  let fresh ← if HostDrive.polls h then ports.poll else pure []
  match hostStep p h fresh with
  | none => pure none
  | some (h', acts) =>
    let produced ← actsM ports h' acts
    let rep ← ports.getReport
    ports.setReported (reportedOf rep)
    pure (some (h'.enqueue produced))

theorem actsM_nil {m : Type → Type} [Monad m] (ports : DrivePorts m) (h' : Host) :
    actsM ports h' [] = pure [] := rfl

theorem actsM_cons {m : Type → Type} [Monad m] (ports : DrivePorts m) (h' : Host) (a : HostAct) (rest : List HostAct) :
    actsM ports h' (a :: rest) = (do let p1 ← actM ports h' a; let p2 ← actsM ports h' rest; pure (p1 ++ p2)) := rfl

theorem actM_record_no_crash (ports : DrivePorts Id) (h' : Host) (ev : SEvent) (src : Option String)
    (hnc : HostDrive.crashesAt ports.crashAfter ports.incPersisted = false) :
    actM ports h' (.record ev src) = [] := by
  simp [actM, bind, pure, hnc]

theorem actM_callLlm_stopped (ports : DrivePorts Id) (h' : Host) (req : LlmReq) (o : VbmWork.Outcome)
    (hst : ports.getStop = some o) :
    actM ports h' (.callLlm req) = [] := by
  simp [actM, bind, pure, hst]

theorem actM_callLlm_go (ports : DrivePorts Id) (h' : Host) (req : LlmReq)
    (hst : ports.getStop = none)
    (hgo : ports.moneyStep h' (ports.callModel req) = false) :
    actM ports h' (.callLlm req) = ports.afterCall h' req (ports.callModel req) := by
  simp [actM, bind, hst, hgo, goesOn]

theorem actM_callLlm_money_stop (ports : DrivePorts Id) (h' : Host) (req : LlmReq)
    (hst : ports.getStop = none)
    (hstop : ports.moneyStep h' (ports.callModel req) = true) :
    actM ports h' (.callLlm req) = [] := by
  simp [actM, bind, pure, hst, hstop, goesOn]

theorem actM_runTools (ports : DrivePorts Id) (h' : Host) (b : List ToolCall) :
    actM ports h' (.runTools b) = (ports.runBatch b).map (·, none) := rfl

theorem actM_gate (ports : DrivePorts Id) (h' : Host) (reply : Payload) :
    actM ports h' (.gate reply) = [(ports.runGate reply, none)] := rfl

theorem actM_report (ports : DrivePorts Id) (h' : Host) (p : Payload) :
    actM ports h' (.report p) = [] := rfl

theorem driveStepM_done (ports : DrivePorts Id) (p : Profile) (h : Host)
    (hd : hostStep p h (if HostDrive.polls h then ports.poll else []) = none) :
    driveStepM ports p h = none := by
  unfold driveStepM
  dsimp only [bind, pure, Id.run]
  cases hp : HostDrive.polls h <;> simp_all

theorem driveStepM_step (ports : DrivePorts Id) (p : Profile) (h h' : Host) (acts : List HostAct)
    (hs : hostStep p h (if HostDrive.polls h then ports.poll else []) = some (h', acts)) :
    driveStepM ports p h = some (h'.enqueue (actsM ports h' acts)) := by
  unfold driveStepM
  dsimp only [bind, pure, Id.run]
  cases hp : HostDrive.polls h <;> simp_all

/-! ## Non-vacuity witnesses -/

example :
    strikeM (m := Id) (none : Option Unit) (fun _ _ => (true, "ok")) "echo" = InterpPlan.noJail := rfl

example :
    strikeWatchedM (m := Id) (none : Option Unit) (fun _ _ => (true, "ok")) "echo" = InterpPlan.noJail := rfl

example :
    strikeWatchedM (m := Id) (some ()) (fun _ c => (true, c)) "scripts/tier1.sh" =
      (true, InterpPlan.gateWatchedCommand "scripts/tier1.sh") := rfl

example :
    runGateM (m := Id) (some ()) (pure #[]) (fun _ _ => pure none) (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (.ref 0 0) =
      InterpPlan.gateDone none none :=
  runGateM_pass () (pure #[]) (fun _ _ => pure none) (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (.ref 0 0) rfl

example :
    runGateM (m := Id) (some ()) (pure #["hi"]) (fun _ t => pure (some ("bad: " ++ t))) (fun _ => pure ())
      (fun _ => pure (.ref 1 4)) (.ref 0 2) =
      InterpPlan.gateDone (some "bad: hi") (some (.ref 1 4)) :=
  runGateM_refuse () (pure #["hi"]) (fun _ t => pure (some ("bad: " ++ t))) (fun _ => pure ())
    (fun _ => pure (.ref 1 4)) (.ref 0 2) "bad: hi" rfl

example :
    (runBatchM (m := Id)
      (fun c => pure (InterpPlan.callDone c true (.ref 0 1), "py", 5))
      (pure 0)
      (fun _ => pure ())
      [⟨1, 0, 0⟩, ⟨2, 1, 1⟩]).length = 2 :=
  runBatchM_length _ _ _ _

example :
    pollM (m := Id) (some ()) (pure []) (pure 0) (fun _ _ => "id") (fun _ _ _ => pure ()) (fun _ => pure [])
      (pure []) (fun _ _ => pure ()) (fun s => pure s) (fun _ => pure ()) (fun _ => pure (.ref 0 0)) 100 (fun _ => pure ()) = [] :=
  pollM_some_empty () (pure []) (pure 0) _ _ (fun _ => pure []) _ _ _ _ _ 100 _ rfl

private def sampleSpendSettings : SpendRun.Settings :=
  { allowance := 100, fuse := 200 }

example :
    moneyStepM (m := Id) (U := Unit) (A := Unit) (some sampleSpendSettings) (pure (none, none)) (pure "") (pure ())
      (fun _ c _ _ _ _ => pure (c, .stop .fuse)) (fun _ => none) (fun _ => pure ()) (fun _ => pure ())
      (pure none) (fun _ => pure ()) "intent" [.llmReply (.ref 0 1) 1 [] false] = true :=
  moneyStepM_stop sampleSpendSettings (pure (none, none)) (pure "") (pure ())
    (fun _ c _ _ _ _ => pure (c, .stop .fuse)) (fun _ => none) (fun _ => pure ()) (fun _ => pure ())
    (pure none) (fun _ => pure ()) "intent" [.llmReply (.ref 0 1) 1 [] false] none none .fuse rfl rfl

private def sampleProfile : Profile :=
  RoleGuard.profileOf 100 10 50 4 0 10 1 0

private def sampleReq : LlmReq :=
  { epoch := 0, context := [], delayMs := 0, handoff := false, final := false }

private def sampleDrivePorts : DrivePorts Id where
  poll := []
  appendJournal := fun _ => ()
  incPersisted := 1
  crashAfter := none
  die := fun _ => ()
  ackInbox := fun _ => ()
  getStop := none
  getReport := none
  applyEnd := fun _ => ()
  callModel := fun _ => [.llmReply (.ref 0 1) 1 [] false]
  moneyStep := fun _ _ => false
  afterCall := fun _ _ evs => evs.map (·, none)
  runBatch := fun _ => []
  monoNanosNow := 0
  runGate := fun _ => InterpPlan.gateDone none none
  noteGate := fun _ => ()
  addGateMs := fun _ => ()
  getStore := #[]
  setReported := fun _ => ()
  replyEnds := false
  session := false
  outcomes := false

example :
    remindM (m := Id) true false (pure .none) (pure false) (fun _ => ()) (fun _ => ()) (fun _ => ())
      (fun _ => pure (.ref 2 10)) sampleReq [] false = some (.ref 2 10) :=
  remindM_some true false (pure .none) (pure false) (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun _ => pure (.ref 2 10)) sampleReq [] false .one rfl

example :
    afterCallM (m := Id) (fun _ _ _ => pure (some (.ref 2 10))) 0 sampleReq [.llmReply (.ref 0 1) 1 [] false] =
      [(.deliver .owner ⟨0, .ref 2 10⟩, none), (.llmReply (.ref 0 1) 1 [] false, none)] :=
  afterCallM_asked (fun _ _ _ => pure (some (.ref 2 10))) 0 sampleReq (.llmReply (.ref 0 1) 1 [] false) [] false
    [.llmReply (.ref 0 1) 1 [] false] rfl

example :
    actM sampleDrivePorts { turn := { agent := agentInit sampleProfile }, queue := [] }
      (.callLlm sampleReq) = [(.llmReply (.ref 0 1) 1 [] false, none)] :=
  actM_callLlm_go sampleDrivePorts _ sampleReq rfl rfl

example :
    driveStepM sampleDrivePorts sampleProfile
      { turn := { agent := agentInit sampleProfile }, queue := [] } = none :=
  driveStepM_done sampleDrivePorts _ _ rfl

/-! ## Hook-bundle wiring for `Lung.Interp` (`InterpHooks`, `runGateH`, `moneyStepH`, `drivePortsH`, `driveH`) -/

/-- Effect callbacks required to assemble `runGate`, `runCall`, `runBatch`, `poll`, `remind`, `moneyStep`,
`afterCall`, `drivePorts`, and `drive` without handler orchestration in `Lung.Interp`. -/
structure InterpHooks (m : Type → Type)
    (Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type) where
  sandbox        : Option Sandbox
  gate           : Option Gate
  inbox          : Option Inbox
  spend          : Option SpendRun.Settings
  admitCap       : Nat
  intent         : String
  replyEnds      : Bool
  session        : Bool
  outcomes       : Bool
  crashAfter     : Option Nat
  hasJournal     : Bool
  getEnv         : String → m (Option String)
  strike         : Sandbox → String → m (Bool × String)
  gateWorkdir    : Gate → String
  runGitStatus   : String → m String
  verifierCheck  : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String)
  getStore       : m (Array String)
  eprintln       : String → m Unit
  putText        : String → m Payload
  excerpt        : String → String → m String
  getCall        : Nat → m Stored.Call
  getPort        : Nat → Port
  portName       : Port → String
  portRun        : Port → String → m (Bool × String)
  monoNanosNow   : m Nat
  recordTools    : CallNumbers.Tools → m Unit
  pump           : m (List String)
  pumpId         : Nat → UInt64 → String
  sendInbox      : Inbox → String → String → m Unit
  listInbox      : Inbox → m (List (String × String))
  getSeen        : m (List String)
  ackInbox       : Inbox → String → m Unit
  addSeen        : List String → m Unit
  getReminders   : m Outcome.Reminders
  getReported    : m Bool
  setReminders   : Outcome.Reminders → m Unit
  setReported    : Bool → m Unit
  appendJournal  : Entry → m Unit
  getMoneyStats  : m (Option Usage × Option Amount)
  getRecentText  : List Block → m String
  getMoney       : m MoneyCtx
  afterReply     : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                   m (MoneyCtx × Spend.Step)
  usageOf        : Option Usage → Option Spend.Usage
  setMoney       : MoneyCtx → m Unit
  incPersisted   : m Nat
  die            : Nat → m Unit
  getStop        : m (Option VbmWork.Outcome)
  getReport      : ReportRef → m (Option String)
  setReport      : ReportRef → Option String → m Unit
  callModel      : LlmReq → m (List SEvent)
  noteGate       : CallNumbers.Rec → m Unit
  addGateMs      : Nat → m Unit

/-- Hook-bundled `applyEnd`. -/
def applyEndH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) (r : Option (Option Entry × String)) : m Unit :=
  applyEndM hk.appendJournal (hk.setReport report) r

/-- Hook-bundled `runGate`: reads `LUNG_PROC_PROGRESS`, selects `strikeWatchedM` or `strikeM`, checks git status
for `changed`, runs `verifierCheck`, and completes via `runGateM`. -/
def runGateH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (reply : Payload) : m SEvent := do
  let check (g : Gate) (text : String) : m (Option String) := do
    let watched := ProcProgress.enabledOf (← hk.getEnv "LUNG_PROC_PROGRESS")
    let strike (cmd : String) : m (Bool × String) :=
      if watched then strikeWatchedM hk.sandbox hk.strike cmd
      else strikeM hk.sandbox hk.strike cmd
    let changed : m Bool := do
      let out ← hk.runGitStatus (hk.gateWorkdir g)
      pure (InterpPlan.changedOf out)
    hk.verifierCheck g text strike changed pure
  runGateM hk.gate hk.getStore check hk.eprintln
    (fun msg => do hk.putText (← hk.excerpt "verify" msg)) reply

/-- Hook-bundled `runCall`. -/
def runCallH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (c : ToolCall) : m (SEvent × String × Nat) :=
  runCallM hk.getCall hk.getPort hk.portName hk.portRun hk.monoNanosNow hk.excerpt hk.eprintln hk.putText hk.admitCap c

/-- Hook-bundled `runBatch`. -/
def runBatchH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (batch : List ToolCall) : m (List SEvent) :=
  runBatchM (runCallH hk) hk.monoNanosNow hk.recordTools batch

/-- Hook-bundled `poll`. -/
def pollH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef) :
    m (List (SEvent × Option String)) :=
  pollM hk.inbox hk.pump hk.monoNanosNow hk.pumpId hk.sendInbox hk.listInbox hk.getSeen hk.ackInbox
    (hk.excerpt "inbox") hk.eprintln hk.putText hk.admitCap hk.addSeen

/-- Hook-bundled `remind`. -/
def remindH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : m (Option Payload) :=
  remindM hk.outcomes hk.replyEnds hk.getReminders hk.getReported hk.setReminders
    hk.appendJournal hk.eprintln (fun msg => do hk.putText (← hk.excerpt "harness" msg)) req calls truncated

/-- Hook-bundled `moneyStep`. -/
def moneyStepH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (h : Host) (report : ReportRef) (evs : List SEvent) : m Bool :=
  moneyStepM hk.spend hk.getMoneyStats (hk.getRecentText h.turn.agent.req.context) hk.getMoney
    hk.afterReply hk.usageOf hk.setMoney hk.eprintln (hk.getReport report) (applyEndH hk report) hk.intent evs

/-- Hook-bundled `afterCall`. -/
def afterCallH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (h' : Host) (req : LlmReq) (evs : List SEvent) : m (List (SEvent × Option String)) :=
  afterCallM (remindH hk) h'.turn.agent.parent req evs

/-- Hook-bundled `DrivePorts`. -/
def drivePortsH {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) : DrivePorts m where
  poll := pollH hk
  appendJournal := hk.appendJournal
  incPersisted := hk.incPersisted
  crashAfter := hk.crashAfter
  die := hk.die
  ackInbox := fun id => do if let some ib := hk.inbox then hk.ackInbox ib id
  getStop := hk.getStop
  getReport := hk.getReport report
  applyEnd := applyEndH hk report
  callModel := hk.callModel
  moneyStep := fun h' evs => moneyStepH hk h' report evs
  afterCall := afterCallH hk
  runBatch := runBatchH hk
  monoNanosNow := hk.monoNanosNow
  runGate := runGateH hk
  noteGate := hk.noteGate
  addGateMs := hk.addGateMs
  getStore := hk.getStore
  setReported := hk.setReported
  replyEnds := hk.replyEnds
  session := hk.session
  outcomes := hk.outcomes

/-- Hook-bundled `drive` loop: runs `driveStepM (drivePortsH hk report)` until quiescence. -/
partial def driveH {m : Type → Type} [Monad m] [Inhabited (m Turn)]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (p : Profile) (h : Host) (report : ReportRef) : m Turn := do
  match ← driveStepM (drivePortsH hk report) p h with
  | none => pure h.turn
  | some h' => driveH hk p h' report

/-! ## Hook-bundle theorems and non-vacuity witnesses (`InterpHooks`) -/

theorem applyEndH_none {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) :
    applyEndH hk report none = pure () := rfl

theorem runCallH_id {P Gate Sandbox Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate P Inbox Usage Amount MoneyCtx ReportRef)
    (c : ToolCall) :
    ∃ h n o, (runCallH hk c).1 = .toolDone ⟨c.id, o⟩ h n :=
  runCallM_id hk.getCall hk.getPort hk.portName hk.portRun hk.monoNanosNow hk.excerpt hk.eprintln hk.putText hk.admitCap c

theorem runBatchH_length {P Gate Sandbox Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate P Inbox Usage Amount MoneyCtx ReportRef)
    (batch : List ToolCall) :
    (runBatchH hk batch).length = batch.length :=
  runBatchM_length (runCallH hk) hk.monoNanosNow hk.recordTools batch

theorem afterCallH_unasked {P Gate Sandbox Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate P Inbox Usage Amount MoneyCtx ReportRef)
    (h' : Host) (req : LlmReq) (evs : List SEvent)
    (h : InterpRun.reminderAsk evs = none) :
    afterCallH hk h' req evs = evs.map (·, none) :=
  afterCallM_unasked (remindH hk) h'.turn.agent.parent req evs h

theorem runGateH_none {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (hnone : hk.gate = none) (reply : Payload) :
    runGateH hk reply = pure (InterpPlan.gateDone none none) := by
  unfold runGateH
  simp [hnone, runGateM]

theorem moneyStepH_off {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (hoff : hk.spend = none) (h : Host) (report : ReportRef) (evs : List SEvent) :
    moneyStepH hk h report evs = pure false := by
  unfold moneyStepH
  simp [hoff, moneyStepM]

theorem pollH_none {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (hnone : hk.inbox = none) :
    pollH hk = pure [] := by
  unfold pollH
  simp [hnone, pollM]

theorem drivePortsH_flags {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) :
    (drivePortsH hk report).crashAfter = hk.crashAfter ∧
    (drivePortsH hk report).replyEnds = hk.replyEnds ∧
    (drivePortsH hk report).session = hk.session ∧
    (drivePortsH hk report).outcomes = hk.outcomes :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem drivePortsH_ackInbox_none {m : Type → Type} [Monad m]
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (hnone : hk.inbox = none) (report : ReportRef) (id : String) :
    (drivePortsH hk report).ackInbox id = pure () := by
  simp [drivePortsH, hnone]

theorem actM_drivePortsH_callLlm_stopped
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) (h' : Host) (req : LlmReq) (o : VbmWork.Outcome)
    (hst : hk.getStop = some o) :
    actM (drivePortsH hk report) h' (.callLlm req) = [] :=
  actM_callLlm_stopped (drivePortsH hk report) h' req o hst

theorem actM_drivePortsH_callLlm_go
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) (h' : Host) (req : LlmReq)
    (hst : hk.getStop = none)
    (hgo : moneyStepH hk h' report (hk.callModel req) = false) :
    actM (drivePortsH hk report) h' (.callLlm req) = afterCallH hk h' req (hk.callModel req) :=
  actM_callLlm_go (drivePortsH hk report) h' req hst hgo

theorem actM_drivePortsH_callLlm_money_stop
    {Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef : Type}
    (hk : InterpHooks Id Sandbox Gate Port Inbox Usage Amount MoneyCtx ReportRef)
    (report : ReportRef) (h' : Host) (req : LlmReq)
    (hst : hk.getStop = none)
    (hstop : moneyStepH hk h' report (hk.callModel req) = true) :
    actM (drivePortsH hk report) h' (.callLlm req) = [] :=
  actM_callLlm_money_stop (drivePortsH hk report) h' req hst hstop

private def sampleInterpHooks :
    InterpHooks Id Unit Unit Unit Unit Unit Unit Unit Unit where
  sandbox := none
  gate := none
  inbox := none
  spend := none
  admitCap := 100
  intent := "intent"
  replyEnds := false
  session := false
  outcomes := false
  crashAfter := none
  hasJournal := false
  getEnv := fun _ => none
  strike := fun _ _ => (false, "")
  gateWorkdir := fun _ => "."
  runGitStatus := fun _ => ""
  verifierCheck := fun _ _ _ _ _ => none
  getStore := #[]
  eprintln := fun _ => ()
  putText := fun _ => .ref 0 0
  excerpt := fun _ s => s
  getCall := fun _ => ⟨"0", "py", ""⟩
  getPort := fun _ => ()
  portName := fun _ => "py"
  portRun := fun _ _ => (true, "")
  monoNanosNow := 0
  recordTools := fun _ => ()
  pump := []
  pumpId := fun _ _ => "id"
  sendInbox := fun _ _ _ => ()
  listInbox := fun _ => []
  getSeen := []
  ackInbox := fun _ _ => ()
  addSeen := fun _ => ()
  getReminders := .none
  getReported := false
  setReminders := fun _ => ()
  setReported := fun _ => ()
  appendJournal := fun _ => ()
  getMoneyStats := (none, none)
  getRecentText := fun _ => ""
  getMoney := ()
  afterReply := fun _ c _ _ _ _ => (c, .continue)
  usageOf := fun _ => none
  setMoney := fun _ => ()
  incPersisted := 1
  die := fun _ => ()
  getStop := none
  getReport := fun _ => none
  setReport := fun _ _ => ()
  callModel := fun _ => [.llmReply (.ref 0 1) 1 [] false]
  noteGate := fun _ => ()
  addGateMs := fun _ => ()

example : runGateH sampleInterpHooks (.ref 0 0) = InterpPlan.gateDone none none :=
  runGateH_none sampleInterpHooks rfl (.ref 0 0)

example : moneyStepH sampleInterpHooks { turn := { agent := agentInit sampleProfile }, queue := [] } () [] = false :=
  moneyStepH_off sampleInterpHooks rfl _ () []

example : pollH sampleInterpHooks = pure [] :=
  pollH_none sampleInterpHooks rfl

example :
    actM (drivePortsH sampleInterpHooks ()) { turn := { agent := agentInit sampleProfile }, queue := [] }
      (.callLlm sampleReq) = [((.llmReply (.ref 0 1) 1 [] false : SEvent), none)] :=
  actM_drivePortsH_callLlm_go sampleInterpHooks () _ sampleReq rfl rfl

/-! ## Raw hook-bundle assembly and remaining wrappers (`onlyIfM`, `dieM`, `rebuildWith`, `mkInterpHooks`) -/

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read and not made. -/
def onlyIfM {m : Type → Type} [Monad m] {α : Type} (flag : Bool) (act : m α) (dflt : α) : m α :=
  if flag then act else pure dflt

theorem onlyIfM_true {m : Type → Type} [Monad m] {α : Type} (act : m α) (dflt : α) :
    onlyIfM true act dflt = act := rfl

theorem onlyIfM_false {m : Type → Type} [Monad m] {α : Type} (act : m α) (dflt : α) :
    onlyIfM false act dflt = pure dflt := rfl

example : onlyIfM (m := Id) true 7 0 = 7 := onlyIfM_true (m := Id) 7 0
example : onlyIfM (m := Id) false 7 0 = 0 := onlyIfM_false (m := Id) 7 0

/-- Simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
def dieM {m : Type → Type} [Monad m] {α : Type}
    (eprintln : String → m Unit) (exitWith : UInt8 → m α) (n : Nat) : m α := do
  eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
  exitWith 9

theorem dieM_eq {m : Type → Type} [Monad m] {α : Type}
    (eprintln : String → m Unit) (exitWith : UInt8 → m α) (n : Nat) :
    dieM eprintln exitWith n =
      (do eprintln s!"[crash] simulated process death after recording event {n}, before its effects"; exitWith 9) := rfl

example : dieM (m := Id) (fun _ => ()) (fun code => code) 3 = 9 := rfl

/-- Journal replay wrapper over a supplied limits parser (`LungSpec.rebuild`). -/
def rebuildWith {Limits : Type}
    (ofJson : LeanJson.Compat.Json → Option Limits)
    (entries : Array Entry) : Except String (Limits × Array String × List SEvent × List String) :=
  rebuild (InterpPlan.limitsOfHeader ofJson) entries

theorem rebuildWith_eq {Limits : Type}
    (ofJson : LeanJson.Compat.Json → Option Limits)
    (entries : Array Entry) :
    rebuildWith ofJson entries = rebuild (InterpPlan.limitsOfHeader ofJson) entries := rfl

example :
    rebuildWith (fun _ => some ()) #[] = .error "journal has no header record" := rfl

/-- Assemble `InterpHooks` in `LungSpec` from raw `IO`/state primitives so `Lung.Interp` performs no
lambda/hook-bundle assembly or orchestration. -/
def mkInterpHooks {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox)
    (gate : Option Gate)
    (inbox : Option Inbox)
    (spend : Option SpendRun.Settings)
    (admitCap : Nat)
    (intent : String)
    (replyEnds session outcomes : Bool)
    (crashAfter : Option Nat)
    (journal : Option Journal)
    (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes)
    (strikeOk : StrikeRes → Bool)
    (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String)
    (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String))
    (eprintln : String → m Unit)
    (putText : String → m Payload)
    (excerpt : String → String → m String)
    (callsRef : R (Array Stored.Call))
    (tools : Array Port)
    (portName : Port → String)
    (portRun : Port → String → m (Bool × String))
    (monoNanosNow : m Nat)
    (statsRef : R Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats)
    (pump : m (List String))
    (pumpId : Nat → UInt64 → String)
    (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem))
    (itemId : MemberItem → String)
    (itemText : MemberItem → String)
    (seenRef : R (List String))
    (ackInbox : Inbox → String → m Unit)
    (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool)
    (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String)
    (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage)
    (persistedRef : R Nat)
    (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome))
    (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit)
    (addGateMs : Nat → Stats → Stats) :
    InterpHooks m Sandbox Gate Port Inbox Usage Amount MoneyCtx (R (Option String)) where
  sandbox := sandbox
  gate := gate
  inbox := inbox
  spend := spend
  admitCap := admitCap
  intent := intent
  replyEnds := replyEnds
  session := session
  outcomes := outcomes
  crashAfter := crashAfter
  hasJournal := journal.isSome
  getEnv := fun k => liftM (getEnv k)
  strike := fun sb c => do
    let r ← strikeRun sb c
    pure (strikeOk r, strikeRender r)
  gateWorkdir := gateWorkdir
  runGitStatus := fun wd => runCmd "git" #["-C", wd, "status", "--porcelain"]
  verifierCheck := verifierCheck
  getStore := getRef storeRef
  eprintln := eprintln
  putText := putText
  excerpt := excerpt
  getCall := fun id => do
    let arr ← getRef callsRef
    pure (arr.getD id default)
  getPort := fun slot => tools[slot]!
  portName := portName
  portRun := portRun
  monoNanosNow := monoNanosNow
  recordTools := fun t => modifyRef statsRef (mergeTools t)
  pump := pump
  pumpId := pumpId
  sendInbox := fun ib id text => do let _ ← sendInbox ib id text; pure ()
  listInbox := fun ib => do
    let arr ← listInbox ib
    pure (arr.toList.map fun it => (itemId it, itemText it))
  getSeen := getRef seenRef
  ackInbox := ackInbox
  addSeen := fun ids => modifyRef seenRef (ids ++ ·)
  getReminders := getRef remindersRef
  getReported := getRef reportedRef
  setReminders := setRef remindersRef
  setReported := setRef reportedRef
  appendJournal := fun en => match journal with | some j => journalAppend j en | none => pure ()
  getMoneyStats := do
    let st ← getRef statsRef
    pure (statsLastUsage st, statsLastReported st)
  getRecentText := fun ctx => do
    let st ← getRef storeRef
    pure (recentText (renderStore st ctx))
  getMoney := getRef moneyRef
  afterReply := afterReply
  usageOf := usageOf
  setMoney := setRef moneyRef
  incPersisted := modifyGetRef persistedRef fun n => (n + 1, n + 1)
  die := dieM eprintln exitWith
  getStop := getRef stopRef
  getReport := getRef
  setReport := setRef
  callModel := callModel
  noteGate := noteGate
  addGateMs := fun ms => modifyRef statsRef (addGateMs ms)

theorem mkInterpHooks_flags {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate) (inbox : Option Inbox)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats) :
    let hk := mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate inbox spend admitCap intent
      replyEnds session outcomes crashAfter journal journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs
    hk.admitCap = admitCap ∧ hk.intent = intent ∧ hk.replyEnds = replyEnds ∧
    hk.session = session ∧ hk.outcomes = outcomes ∧ hk.crashAfter = crashAfter ∧ hk.hasJournal = journal.isSome :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mkInterpHooks_runGitStatus {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate) (inbox : Option Inbox)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats)
    (wd : String) :
    (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate inbox spend admitCap intent
      replyEnds session outcomes crashAfter journal journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs).runGitStatus wd =
      runCmd "git" #["-C", wd, "status", "--porcelain"] := rfl

theorem mkInterpHooks_appendJournal_none {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate) (inbox : Option Inbox)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats)
    (en : Entry) :
    (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate inbox spend admitCap intent
      replyEnds session outcomes crashAfter (none : Option Journal) journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs).appendJournal en = pure () := rfl

theorem mkInterpHooks_appendJournal_some {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate) (inbox : Option Inbox)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (j : Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats)
    (en : Entry) :
    (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate inbox spend admitCap intent
      replyEnds session outcomes crashAfter (some j) journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs).appendJournal en = journalAppend j en := rfl

theorem mkInterpHooks_runGateH_none {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (inbox : Option Inbox)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats)
    (reply : Payload) :
    runGateH (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox (none : Option Gate) inbox spend admitCap intent
      replyEnds session outcomes crashAfter journal journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs) reply =
      pure (InterpPlan.gateDone none none) :=
  runGateH_none _ rfl reply

theorem mkInterpHooks_moneyStepH_off {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate) (inbox : Option Inbox)
    (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats)
    (h : Host) (report : R (Option String)) (evs : List SEvent) :
    moneyStepH (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate inbox none admitCap intent
      replyEnds session outcomes crashAfter journal journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs) h report evs = pure false :=
  moneyStepH_off _ rfl h report evs

theorem mkInterpHooks_pollH_none {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    {R : Type → Type} {Sandbox Gate Port Inbox Journal StrikeRes Usage Amount MoneyCtx Stats ToolOut MemberItem MsgBlock : Type}
    [Inhabited Port]
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (sandbox : Option Sandbox) (gate : Option Gate)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → m Unit)
    (getEnv : String → base (Option String))
    (strikeRun : Sandbox → String → m StrikeRes) (strikeOk : StrikeRes → Bool) (strikeRender : StrikeRes → String)
    (gateWorkdir : Gate → String) (runCmd : String → Array String → m String)
    (verifierCheck : Gate → String → (String → m (Bool × String)) → m Bool → (String → m String) → m (Option String))
    (storeRef : R (Array String)) (eprintln : String → m Unit) (putText : String → m Payload)
    (excerpt : String → String → m String) (callsRef : R (Array Stored.Call)) (tools : Array Port)
    (portName : Port → String) (portRun : Port → String → m (Bool × String)) (monoNanosNow : m Nat)
    (statsRef : R Stats) (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : m (List String))
    (pumpId : Nat → UInt64 → String) (sendInbox : Inbox → String → String → m ToolOut)
    (listInbox : Inbox → m (Array MemberItem)) (itemId : MemberItem → String) (itemText : MemberItem → String)
    (seenRef : R (List String)) (ackInbox : Inbox → String → m Unit) (remindersRef : R Outcome.Reminders)
    (reportedRef : R Bool) (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount) (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String) (moneyRef : R MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  m (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : R Nat) (exitWith : UInt8 → m Unit)
    (stopRef : R (Option VbmWork.Outcome)) (callModel : LlmReq → m (List SEvent))
    (noteGate : CallNumbers.Rec → m Unit) (addGateMs : Nat → Stats → Stats) :
    pollH (mkInterpHooks getRef modifyRef modifyGetRef setRef sandbox gate (none : Option Inbox) spend admitCap intent
      replyEnds session outcomes crashAfter journal journalAppend getEnv strikeRun strikeOk strikeRender
      gateWorkdir runCmd verifierCheck storeRef eprintln putText excerpt callsRef tools portName portRun
      monoNanosNow statsRef mergeTools pump pumpId sendInbox listInbox itemId itemText seenRef ackInbox
      remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef afterReply
      usageOf persistedRef exitWith stopRef callModel noteGate addGateMs) = pure [] :=
  pollH_none _ rfl

/-- Non-vacuity: `mkInterpHooks` builds a concrete `Id`-monad hook bundle whose `hasJournal`, `runGitStatus`,
`runGateH`, and `pollH` agree with the theorems above. -/
example :
    let hk : InterpHooks Id Unit Unit Unit Unit Unit Unit Unit (Option String) := mkInterpHooks (m := Id) (base := Id) (R := fun α => α) (MemberItem := Unit) (MsgBlock := Unit)
      (fun x => x) (fun _ _ => ()) (fun x f => (f x).1) (fun _ _ => ())
      (none : Option Unit) (none : Option Unit) (none : Option Unit) none 0 "task"
      false false false none (none : Option Unit) (fun _ _ => ()) (fun _ => none)
      (fun _ _ => (true, "")) (·.1) (·.2) (fun _ => "") (fun cmd args => s!"{cmd}:{args.size}")
      (fun _ _ _ _ _ => none) #[] (fun _ => ()) (fun _ => .ref 0 0) (fun _ s => s)
      #[] #[] (fun _ => "") (fun _ _ => (true, "")) 0 () (fun _ x => x) [] (fun _ _ => "")
      (fun _ _ _ => ()) (fun _ => #[]) (fun _ => "") (fun _ => "") [] (fun _ _ => ())
      .none false (fun _ => none) (fun _ => none) (fun _ _ => #[]) (fun _ => "") ()
      (fun _ m _ _ _ _ => (m, .continue)) (fun _ => none) 0 (fun _ => ()) none
      (fun _ => []) (fun _ => ()) (fun _ x => x)
    hk.hasJournal = false ∧
    hk.runGitStatus "/w" = "git:4" ∧
    runGateH hk (.ref 0 0) = InterpPlan.gateDone none none ∧
    pollH hk = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Concrete `IO` hook-bundle assembly (`ioInterpHooks`) -/

/-- Assemble `InterpHooks` for `IO` in `LungSpec.InterpStep` from `Env` fields and concrete `IO` port
callbacks, absorbing `ST.Ref`, `IO.getEnv`, `IO.eprintln`, `IO.monoNanosNow`, `IO.Process.exit`,
`IO.Process.output`, `PyStrike.Reply`, `InboxFiles.Item`, `InboxFiles.Backend`, `FinishCheck.ioCfg`, and
`ToolPorts.ToolPortM IO` projections out of `Lung.Interp`. -/
def ioInterpHooks
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sandbox : Option Sandbox)
    (gate : Option FinishCheck.ioCfg)
    (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings)
    (admitCap : Nat)
    (intent : String)
    (replyEnds session outcomes : Bool)
    (crashAfter : Option Nat)
    (journal : Option Journal)
    (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String))
    (putText : String → IO Payload)
    (excerpt : String → String → IO String)
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (statsRef : IO.Ref Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats)
    (pump : IO (List String))
    (pumpId : Nat → UInt64 → String)
    (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders)
    (reportedRef : IO.Ref Bool)
    (statsLastUsage : Stats → Option Usage)
    (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage)
    (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome))
    (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit)
    (addGateMs : Nat → Stats → Stats) :
    InterpHooks IO Sandbox FinishCheck.ioCfg (ToolPorts.ToolPortM IO) InboxFiles.Backend
      Usage Amount MoneyCtx (IO.Ref (Option String)) :=
  mkInterpHooks
    ST.Ref.get
    ST.Ref.modify
    ST.Ref.modifyGet
    ST.Ref.set
    sandbox
    gate
    inbox
    spend
    admitCap
    intent
    replyEnds
    session
    outcomes
    crashAfter
    journal
    journalAppend
    IO.getEnv
    strikeRun
    PyStrike.Reply.ok
    PyStrike.Reply.render
    (·.workdir)
    (fun cmd args => do let o ← IO.Process.output { cmd, args }; pure o.stdout)
    FinishCheck.ioCheck
    storeRef
    IO.eprintln
    putText
    excerpt
    callsRef
    tools
    (·.name)
    (·.run)
    IO.monoNanosNow
    statsRef
    mergeTools
    pump
    pumpId
    InboxFiles.BackendM.send
    InboxFiles.BackendM.list
    InboxFiles.Item.id
    InboxFiles.Item.text
    seenRef
    InboxFiles.BackendM.ack
    remindersRef
    reportedRef
    statsLastUsage
    statsLastReported
    renderStore
    recentText
    moneyRef
    afterReply
    usageOf
    persistedRef
    IO.Process.exit
    stopRef
    callModel
    noteGate
    addGateMs

theorem ioInterpHooks_flags
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg) (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : IO (List String))
    (pumpId : Nat → UInt64 → String) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (statsLastUsage : Stats → Option Usage) (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) (addGateMs : Nat → Stats → Stats) :
    let hk := ioInterpHooks sandbox gate inbox spend admitCap intent replyEnds session outcomes crashAfter
      journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef mergeTools pump
      pumpId seenRef remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef
      afterReply usageOf persistedRef stopRef callModel noteGate addGateMs
    hk.admitCap = admitCap ∧ hk.intent = intent ∧ hk.replyEnds = replyEnds ∧
    hk.session = session ∧ hk.outcomes = outcomes ∧ hk.crashAfter = crashAfter ∧ hk.hasJournal = journal.isSome :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ioInterpHooks_runGateH_none
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sandbox : Option Sandbox) (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : IO (List String))
    (pumpId : Nat → UInt64 → String) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (statsLastUsage : Stats → Option Usage) (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) (addGateMs : Nat → Stats → Stats)
    (reply : Payload) :
    runGateH (ioInterpHooks sandbox none inbox spend admitCap intent replyEnds session outcomes crashAfter
      journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef mergeTools pump
      pumpId seenRef remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef
      afterReply usageOf persistedRef stopRef callModel noteGate addGateMs) reply =
      pure (InterpPlan.gateDone none none) :=
  runGateH_none _ rfl reply

theorem ioInterpHooks_moneyStepH_off
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg) (inbox : Option InboxFiles.Backend)
    (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : IO (List String))
    (pumpId : Nat → UInt64 → String) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (statsLastUsage : Stats → Option Usage) (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) (addGateMs : Nat → Stats → Stats)
    (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) :
    moneyStepH (ioInterpHooks sandbox gate inbox none admitCap intent replyEnds session outcomes crashAfter
      journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef mergeTools pump
      pumpId seenRef remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef
      afterReply usageOf persistedRef stopRef callModel noteGate addGateMs) h report evs = pure false :=
  moneyStepH_off _ rfl h report evs

theorem ioInterpHooks_pollH_none
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (mergeTools : CallNumbers.Tools → Stats → Stats) (pump : IO (List String))
    (pumpId : Nat → UInt64 → String) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (statsLastUsage : Stats → Option Usage) (statsLastReported : Stats → Option Amount)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) (addGateMs : Nat → Stats → Stats) :
    pollH (ioInterpHooks sandbox gate none spend admitCap intent replyEnds session outcomes crashAfter
      journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef mergeTools pump
      pumpId seenRef remindersRef reportedRef statsLastUsage statsLastReported renderStore recentText moneyRef
      afterReply usageOf persistedRef stopRef callModel noteGate addGateMs) = pure [] :=
  pollH_none _ rfl

/-- Non-vacuity witness for `ioInterpHooks`: `hasJournal`, `runGateH`, and `pollH`
reduce in `IO` when all optional ports (`gate`, `inbox`, `spend`, `journal`) are `none`. -/
example (storeRef : IO.Ref (Array String)) (callsRef : IO.Ref (Array Stored.Call))
    (statsRef : IO.Ref Unit) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (moneyRef : IO.Ref Unit) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) :
    let hk := ioInterpHooks (Sandbox := Unit) (Journal := Unit) (Usage := Unit) (Amount := Unit) (MsgBlock := Unit)
      none none none none 100 "task" false false false none none (fun _ _ => pure ())
      (fun _ _ => pure (PyStrike.Reply.mk false (.str "") "" "" none)) storeRef (fun _ => pure (.ref 0 0)) (fun _ s => pure s)
      callsRef #[] statsRef (fun _ s => s) (pure []) (fun _ _ => "id") seenRef remindersRef reportedRef
      (fun _ => none) (fun _ => none) (fun _ _ => #[]) (fun _ => "") moneyRef
      (fun _ m _ _ _ _ => pure (m, .continue)) (fun _ => none) persistedRef stopRef
      (fun _ => pure []) (fun _ => pure ()) (fun _ s => s)
    hk.hasJournal = false ∧
    runGateH hk (.ref 0 0) = pure (InterpPlan.gateDone none none) ∧
    pollH hk = pure [] :=
  ⟨rfl, runGateH_none _ rfl (.ref 0 0), pollH_none _ rfl⟩

/-! ## `InterpStatsAdapter` and `IO` wrappers (`ioDie`, `ioRebuild`, `ioInterpHooksWithStats`, `ioDriveWithStats`) -/

/-- Adapter for the interpreter's `Stats` fields read and updated by `Lung.Interp` (`tools`, `gateMs`,
`lastUsage`, `lastReported`), moving the `tools.merge` and `gateMs + ms` update helpers into
`LungSpec.InterpStep`. -/
structure InterpStatsAdapter (Stats Usage Amount : Type) where
  tools : Stats → CallNumbers.Tools
  setTools : Stats → CallNumbers.Tools → Stats
  gateMs : Stats → Nat
  setGateMs : Stats → Nat → Stats
  lastUsage : Stats → Option Usage
  lastReported : Stats → Option Amount

/-- Merge tool-timing numbers into `Stats` via `InterpStatsAdapter`. -/
def InterpStatsAdapter.mergeTools {Stats Usage Amount : Type}
    (sa : InterpStatsAdapter Stats Usage Amount) (t : CallNumbers.Tools) (s : Stats) : Stats :=
  sa.setTools s ((sa.tools s).merge t)

/-- Add gate wall-clock milliseconds into `Stats` via `InterpStatsAdapter`. -/
def InterpStatsAdapter.addGateMs {Stats Usage Amount : Type}
    (sa : InterpStatsAdapter Stats Usage Amount) (ms : Nat) (s : Stats) : Stats :=
  sa.setGateMs s (sa.gateMs s + ms)

theorem InterpStatsAdapter.mergeTools_eq {Stats Usage Amount : Type}
    (sa : InterpStatsAdapter Stats Usage Amount) (t : CallNumbers.Tools) (s : Stats) :
    sa.mergeTools t s = sa.setTools s ((sa.tools s).merge t) := rfl

theorem InterpStatsAdapter.addGateMs_eq {Stats Usage Amount : Type}
    (sa : InterpStatsAdapter Stats Usage Amount) (ms : Nat) (s : Stats) :
    sa.addGateMs ms s = sa.setGateMs s (sa.gateMs s + ms) := rfl

theorem InterpStatsAdapter.addGateMs_zero {Stats Usage Amount : Type}
    (sa : InterpStatsAdapter Stats Usage Amount) (s : Stats) :
    sa.addGateMs 0 s = sa.setGateMs s (sa.gateMs s) := by
  simp [InterpStatsAdapter.addGateMs]

/-- Concrete `IO` simulated-crash wrapper (`dieM IO.eprintln IO.Process.exit`). -/
def ioDie : Nat → IO Unit :=
  dieM IO.eprintln IO.Process.exit

theorem ioDie_eq (n : Nat) :
    ioDie n = dieM IO.eprintln IO.Process.exit n := rfl

/-- Concrete `IO` journal-replay wrapper over a supplied limits parser. -/
def ioRebuild {Limits : Type}
    (ofJson : LeanJson.Compat.Json → Option Limits)
    (entries : Array Entry) : Except String (Limits × Array String × List SEvent × List String) :=
  rebuildWith ofJson entries

theorem ioRebuild_eq {Limits : Type}
    (ofJson : LeanJson.Compat.Json → Option Limits) (entries : Array Entry) :
    ioRebuild ofJson entries = rebuildWith ofJson entries := rfl

/-- Assemble `InterpHooks` for `IO` using `InterpStatsAdapter` so `Lung.Interp` supplies only
field projections/setters and `Env` bindings without inline `tools.merge` or `gateMs + ms` lambdas. -/
def ioInterpHooksWithStats
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox)
    (gate : Option FinishCheck.ioCfg)
    (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings)
    (admitCap : Nat)
    (intent : String)
    (replyEnds session outcomes : Bool)
    (crashAfter : Option Nat)
    (journal : Option Journal)
    (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String))
    (putText : String → IO Payload)
    (excerpt : String → String → IO String)
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (statsRef : IO.Ref Stats)
    (pump : IO (List String))
    (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders)
    (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage)
    (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome))
    (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) :
    InterpHooks IO Sandbox FinishCheck.ioCfg (ToolPorts.ToolPortM IO) InboxFiles.Backend
      Usage Amount MoneyCtx (IO.Ref (Option String)) :=
  ioInterpHooks
    sandbox
    gate
    inbox
    spend
    admitCap
    intent
    replyEnds
    session
    outcomes
    crashAfter
    journal
    journalAppend
    strikeRun
    storeRef
    putText
    excerpt
    callsRef
    tools
    statsRef
    sa.mergeTools
    pump
    pumpId
    seenRef
    remindersRef
    reportedRef
    sa.lastUsage
    sa.lastReported
    renderStore
    recentText
    moneyRef
    afterReply
    usageOf
    persistedRef
    stopRef
    callModel
    noteGate
    sa.addGateMs

/-- Run the host loop to quiescence via `ioInterpHooksWithStats`. -/
partial def ioDriveWithStats
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox)
    (gate : Option FinishCheck.ioCfg)
    (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings)
    (admitCap : Nat)
    (intent : String)
    (replyEnds session outcomes : Bool)
    (crashAfter : Option Nat)
    (journal : Option Journal)
    (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String))
    (putText : String → IO Payload)
    (excerpt : String → String → IO String)
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (statsRef : IO.Ref Stats)
    (pump : IO (List String))
    (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders)
    (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock)
    (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage)
    (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome))
    (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit)
    (p : Profile) (h : Host) (report : IO.Ref (Option String)) : IO Turn :=
  driveH
    (ioInterpHooksWithStats sa sandbox gate inbox spend admitCap intent replyEnds session outcomes crashAfter
      journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef pump seenRef
      remindersRef reportedRef renderStore recentText moneyRef afterReply usageOf persistedRef stopRef
      callModel noteGate)
    p h report

theorem ioInterpHooksWithStats_flags
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg) (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (pump : IO (List String)) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) :
    let hk := ioInterpHooksWithStats sa sandbox gate inbox spend admitCap intent replyEnds session outcomes
      crashAfter journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef pump
      seenRef remindersRef reportedRef renderStore recentText moneyRef afterReply usageOf persistedRef
      stopRef callModel noteGate
    hk.admitCap = admitCap ∧ hk.intent = intent ∧ hk.replyEnds = replyEnds ∧
    hk.session = session ∧ hk.outcomes = outcomes ∧ hk.crashAfter = crashAfter ∧ hk.hasJournal = journal.isSome :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ioInterpHooksWithStats_runGateH_none
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox) (inbox : Option InboxFiles.Backend)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (pump : IO (List String)) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit)
    (reply : Payload) :
    runGateH (ioInterpHooksWithStats sa sandbox none inbox spend admitCap intent replyEnds session outcomes
      crashAfter journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef pump
      seenRef remindersRef reportedRef renderStore recentText moneyRef afterReply usageOf persistedRef
      stopRef callModel noteGate) reply = pure (InterpPlan.gateDone none none) :=
  runGateH_none _ rfl reply

theorem ioInterpHooksWithStats_moneyStepH_off
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg) (inbox : Option InboxFiles.Backend)
    (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (pump : IO (List String)) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit)
    (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) :
    moneyStepH (ioInterpHooksWithStats sa sandbox gate inbox none admitCap intent replyEnds session outcomes
      crashAfter journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef pump
      seenRef remindersRef reportedRef renderStore recentText moneyRef afterReply usageOf persistedRef
      stopRef callModel noteGate) h report evs = pure false :=
  moneyStepH_off _ rfl h report evs

theorem ioInterpHooksWithStats_pollH_none
    {Sandbox Journal Usage Amount MoneyCtx Stats MsgBlock : Type}
    (sa : InterpStatsAdapter Stats Usage Amount)
    (sandbox : Option Sandbox) (gate : Option FinishCheck.ioCfg)
    (spend : Option SpendRun.Settings) (admitCap : Nat) (intent : String)
    (replyEnds session outcomes : Bool) (crashAfter : Option Nat)
    (journal : Option Journal) (journalAppend : Journal → Entry → IO Unit)
    (strikeRun : Sandbox → String → IO PyStrike.Reply)
    (storeRef : IO.Ref (Array String)) (putText : String → IO Payload)
    (excerpt : String → String → IO String) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (statsRef : IO.Ref Stats)
    (pump : IO (List String)) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (renderStore : Array String → List Block → Array MsgBlock) (recentText : Array MsgBlock → String)
    (moneyRef : IO.Ref MoneyCtx)
    (afterReply : Option SpendRun.Settings → MoneyCtx → String → String → Option Spend.Usage → Option Amount →
                  IO (MoneyCtx × Spend.Step))
    (usageOf : Option Usage → Option Spend.Usage) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) (callModel : LlmReq → IO (List SEvent))
    (noteGate : CallNumbers.Rec → IO Unit) :
    pollH (ioInterpHooksWithStats sa sandbox gate none spend admitCap intent replyEnds session outcomes
      crashAfter journal journalAppend strikeRun storeRef putText excerpt callsRef tools statsRef pump
      seenRef remindersRef reportedRef renderStore recentText moneyRef afterReply usageOf persistedRef
      stopRef callModel noteGate) = pure [] :=
  pollH_none _ rfl

/-- Non-vacuity witness for `InterpStatsAdapter` and `ioInterpHooksWithStats`. -/
example (storeRef : IO.Ref (Array String)) (callsRef : IO.Ref (Array Stored.Call))
    (statsRef : IO.Ref (CallNumbers.Tools × Nat)) (seenRef : IO.Ref (List String))
    (remindersRef : IO.Ref Outcome.Reminders) (reportedRef : IO.Ref Bool)
    (moneyRef : IO.Ref Unit) (persistedRef : IO.Ref Nat)
    (stopRef : IO.Ref (Option VbmWork.Outcome)) :
    let sa : InterpStatsAdapter (CallNumbers.Tools × Nat) Unit Unit :=
      ⟨Prod.fst, (fun s t => (t, s.2)), Prod.snd, (fun s ms => (s.1, ms)), (fun _ => none), (fun _ => none)⟩
    let hk := ioInterpHooksWithStats (Sandbox := Unit) (Journal := Unit) (MsgBlock := Unit)
      sa none none none none 100 "task" false false false none none (fun _ _ => pure ())
      (fun _ _ => pure (PyStrike.Reply.mk false (.str "") "" "" none)) storeRef (fun _ => pure (.ref 0 0)) (fun _ s => pure s)
      callsRef #[] statsRef (pure []) seenRef remindersRef reportedRef (fun _ _ => #[]) (fun _ => "")
      moneyRef (fun _ m _ _ _ _ => pure (m, .continue)) (fun _ => none) persistedRef stopRef
      (fun _ => pure []) (fun _ => pure ())
    sa.addGateMs 7 (.none, 5) = (.none, 12) ∧
    hk.hasJournal = false ∧
    runGateH hk (.ref 0 0) = pure (InterpPlan.gateDone none none) ∧
    pollH hk = pure [] :=
  ⟨rfl, rfl, runGateH_none _ rfl (.ref 0 0), pollH_none _ rfl⟩

end LungSpec.InterpStep
