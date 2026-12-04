import LungSpec.InterpRun
import LungSpec.Provenance
import LungSpec.CallNumbers
import LungSpec.SpendCall
import LungSpec.SpendRun
import LungSpec.OutcomeEnd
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

/-- Run a verify command in the jail if present, otherwise return `InterpPlan.noJail`. -/
def strikeM {m : Type → Type} [Monad m] {S : Type}
    (sandbox : Option S)
    (runStrike : S → String → m (Bool × String))
    (cmd : String) : m (Bool × String) :=
  match sandbox with
  | none => pure InterpPlan.noJail
  | some sb => runStrike sb (InterpPlan.gateCommand cmd)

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

/-- Monadic orchestration of `runCall`: looks up the provider call and tool port, times the port execution,
excerpts and logs the output, stores the encoded tool result, and returns `(callDone c ran payload, portName, ms)`. -/
def runCallM {m : Type → Type} [Monad m] {P : Type}
    (getCall : Nat → m Stored.Call)
    (getPort : Nat → P)
    (portName : P → String)
    (portRun : P → String → m (Bool × String))
    (monoNanosNow : m Nat)
    (excerpt : String → String → m String)
    (eprintln : String → m Unit)
    (put : String → m Payload)
    (c : ToolCall) : m (SEvent × String × Nat) := do
  let call ← getCall c.id
  let port := getPort (InterpPlan.toolSlot c.tool)
  let pname := portName port
  let t0 ← monoNanosNow
  let (ran, text) ← portRun port call.args
  let t1 ← monoNanosNow
  let ms := CallNumbers.ms t0 t1
  let msg ← excerpt pname text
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
    (put : String → Id Payload) (c : ToolCall) :
    ∃ h n o, (runCallM getCall getPort portName portRun monoNanosNow excerpt eprintln put c).1 =
      .toolDone ⟨c.id, o⟩ h n := by
  simp only [runCallM, bind, pure]
  exact InterpPlan.callDone_id c _ _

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

/-! ## Non-vacuity witnesses -/

example :
    strikeM (m := Id) (none : Option Unit) (fun _ _ => (true, "ok")) "echo" = InterpPlan.noJail := rfl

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

end LungSpec.InterpStep
