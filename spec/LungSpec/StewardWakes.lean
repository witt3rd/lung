import LungSpec.Addressing
import LungSpec.PlanState
import LungSpec.StewardPlan
/-! # LungSpec.StewardWakes: typed wake messages, `reply_to` attachment, and shadow actions (Slice 0 steps 2-3), **unwired**

The project steward is an identity woken by inbox messages (`pgmq`), never by a host timer or cron unit (`docs/decisions/0053`, `0080`,
`docs/studies/self-governance/handover.md` Slice 0 steps 2-3). Nothing imports it; no `impl/` binds it yet. Generic: no project, host, or person is named;
the timer `period` and `freeSlots` are data supplied by the caller, never defaults of this module.

* **Wake messages** (`WakeMessage`): `outcomeWake` (worker item finished or reaped), `timerWake` (delayed self-posted successor wake so a dry queue is noticed),
  `askAnswered` (human/delegate resolved an ask), and `wakeHint` (`lung_ready` notification, never the arbiter).
* **`reply_to` attachment** (`attachSteward`, `outcomeReply`): attaches `reply_to = some steward` to a worker item's `Addressing` and reuses `Addressing.reply`
  to route the outcome back to the steward without chaining (`replyTo = none`).
* **Pure shadow/live step** (`stepWake`): reuses `StewardPlan.plan` over `StewardPlan.Inputs`, deduplicates wakes by `idempotencyKey`, posts the next delayed
  `timerWake` unless `deliberateQuiet = true`, and in `Mode.shadow` emits only `shadowProposal` data (never `sendToPool`).

Proved, each beside a non-vacuity witness:
* `wake_idempotent`: arriving twice with the same wake produces no effects the second time.
* `timerWake_same_slot_idempotent`: two `timerWake`s in the same `now / period` slot share one `idempotencyKey`.
* `successor_wake_posted`: unless `deliberateQuiet = true` (or `period = 0`), a new wake always posts its delayed successor `timerWake` to the same steward.
* `shadow_never_sends_to_pool`: in `Mode.shadow`, no effect is ever `sendToPool`.
* `attachSteward_routes_outcome`: attaching `reply_to = some steward` routes `outcomeReply` to `steward` with `replyTo = none`.
* `wakeFor_wakeAsMsg_none`: `wakeFor (wakeAsMsg w) = none` for every `WakeMessage` (a wake can never trigger another wake).

Not proved: that `pgmq` delivers the message or honours `p_delay` (the queue port's contract), or that `PlanState` and `Snapshot` match Postgres (the `StatePort` contract). -/
namespace LungSpec.StewardWakes
open LeanJson.Compat

/-- Typed wake messages a project steward receives through its inbox. -/
inductive WakeMessage where
  /-- A worker item commissioned with `reply_to` finished or was reaped. -/
  | outcomeWake (steward : String) (itemId : String) (gen : Nat) (outcomeKind : String) (atUs : Nat)
  /-- A delayed self-posted wake so a dry queue is noticed (never a cron/systemd timer). -/
  | timerWake (steward : String) (period : Nat) (slot : Nat)
  /-- An ask was answered or changed. -/
  | askAnswered (steward : String) (askId : String) (answerId : String)
  /-- A `lung_ready` notification hint (never the arbiter). -/
  | wakeHint (steward : String) (queue : String) (lane : String)
  deriving DecidableEq, Repr

/-- The steward identity this wake addresses. -/
def WakeMessage.steward : WakeMessage → String
  | .outcomeWake s _ _ _ _ => s
  | .timerWake s _ _ => s
  | .askAnswered s _ _ => s
  | .wakeHint s _ _ => s

/-- Deterministic idempotency key so duplicate `pgmq` deliveries collapse to one wake. -/
def WakeMessage.idempotencyKey : WakeMessage → String
  | .outcomeWake s item gen _ _ => s!"outcome:{s}:{item}:{gen}"
  | .timerWake s period slot => s!"timer:{s}:{period}:{slot}"
  | .askAnswered s askId ansId => s!"ask:{s}:{askId}:{ansId}"
  | .wakeHint s q lane => s!"hint:{s}:{q}:{lane}"

/-- Inbox addressing of a wake: always `to = steward`, never `replyTo` (a wake never chains). -/
def WakeMessage.address (w : WakeMessage) : Addressing.Addressing :=
  { to := some w.steward }

/-- Construct a `timerWake` for instant `now` and `period` (data). Refuses `period = 0`. -/
def mkTimerWake (steward : String) (period now : Nat) : Except String WakeMessage :=
  if period = 0 then .error "period must be positive"
  else .ok (.timerWake steward period (now / period))

/-- Every project implicitly has a steward identity: `steward:<project>`. -/
def implicitSteward (project : String) : String :=
  s!"steward:{project}"

/-- Reconciliation 2.2.3: an outcome wake on the shared pool is not a private
    inbox delivery. Only the declared project's steward can process it there.
    This checks the routing pair, not authentication of the project UUID. -/
def poolOutcomeAddress (project recipient : String) : Bool :=
  project != "" && recipient == implicitSteward project

theorem poolOutcomeAddress_iff (project recipient : String) :
    poolOutcomeAddress project recipient = true ↔
      project ≠ "" ∧ recipient = implicitSteward project := by
  simp [poolOutcomeAddress]

example : poolOutcomeAddress "demo" "steward:demo" = true ∧
    poolOutcomeAddress "demo" "requester" = false ∧
    poolOutcomeAddress "demo" "steward:another" = false := by decide

/-- Attach a steward to a worker item via `reply_to`. -/
def attachSteward (steward : String) (addr : Addressing.Addressing) : Addressing.Addressing :=
  { addr with replyTo := some steward }

/-- Resolve the target steward for a project item: explicit `reply_to` if present,
    otherwise the project's implicit steward `steward:<project>` (when `project` is non-empty). -/
def stewardFor (addr : Addressing.Addressing) (project : String) : Option String :=
  match addr.replyTo with
  | some s => some s
  | none => if project.isEmpty then none else some (implicitSteward project)

/-- Route a worker item's terminal outcome to its `reply_to` steward using `Addressing.reply`. -/
def outcomeReply (addr : Addressing.Addressing) (itemId : String) (gen : Nat) (outcomeKind : String) (atUs : Nat) :
    Option WakeMessage :=
  match Addressing.reply addr outcomeKind with
  | none => none
  | some (replyAddr, kind) =>
    replyAddr.to.map fun s => .outcomeWake s itemId gen kind atUs

/-- Unconditionally route a worker item's terminal outcome to its steward (`reply_to` or `steward:<project>`). -/
def outcomeWakeFor (addr : Addressing.Addressing) (project itemId : String) (gen : Nat)
    (outcomeKind : String) (atUs : Nat) : Option WakeMessage :=
  (stewardFor addr project).map fun s => .outcomeWake s itemId gen outcomeKind atUs

/-- Closed set of wake `kind` strings that must never trigger another wake. -/
def isWakeKind (k : String) : Bool :=
  k == "outcome_wake" || k == "timer_wake" || k == "ask_answered" || k == "wake_hint"

/-- Serialize a `WakeMessage` as a queue message JSON object (matching `lung.enqueue_outcome_wake` / `StewardRun.encodeWake`). -/
def wakeAsMsg (w : WakeMessage) : Json :=
  let kindStr := match w with
    | .outcomeWake .. => "outcome_wake"
    | .timerWake .. => "timer_wake"
    | .askAnswered .. => "ask_answered"
    | .wakeHint .. => "wake_hint"
  let extra : List (String × Json) := match w with
    | .outcomeWake _ itemId gen okind atUs =>
      [("item_id", .str itemId), ("gen", toJson gen), ("outcome_kind", .str okind), ("at_us", toJson atUs)]
    | .timerWake _ period slot =>
      [("period", toJson period), ("slot", toJson slot)]
    | .askAnswered _ askId ansId =>
      [("ask_id", .str askId), ("answer_id", .str ansId)]
    | .wakeHint _ q lane =>
      [("queue", .str q), ("lane", .str lane)]
  Json.mkObj ([("id", .str w.idempotencyKey), ("kind", .str kindStr), ("to", .str w.steward), ("steward", .str w.steward)] ++ extra)

/-- Read an optional string field from a JSON object, returning `""` when absent or non-string. -/
private def strField (msg : Json) (k : String) : String :=
  match (msg.getObjVal? k).toOption with
  | some (.str s) => s
  | _ => ""

/-- A misdirected pool wake is a failed notification, not a new assignment
    and not evidence that the original worker failed. -/
def wakeRefusal (queue : String) (body : Json) : Option String :=
  if queue == "pool" && strField body "kind" == "outcome_wake" &&
      !poolOutcomeAddress (strField body "project") (strField body "steward") then
    some "{\"outcome\":\"blocked\",\"kind\":\"misdirectedWake\",\"what\":\"Expected the project steward or a registered reply inbox\"}"
  else none

theorem poolWake_admitted (body : Json) (h : strField body "kind" = "outcome_wake") :
    wakeRefusal "pool" body = none ↔ strField body "project" ≠ "" ∧
      strField body "steward" = implicitSteward (strField body "project") := by
  rw [← poolOutcomeAddress_iff]
  simp [wakeRefusal, h]

example : wakeRefusal "pool" (Json.mkObj [("kind", "outcome_wake"), ("project", "demo"),
    ("steward", "steward:demo")]) = none := by decide +kernel

/-- Pure model of `lung.enqueue_outcome_wake`: given a finished/reaped pool message `msg`,
    returns `none` if `msg` is itself a wake (by `kind` or `id` prefix) or has no target steward,
    and `some steward` otherwise. -/
def wakeFor (msg : Json) : Option String :=
  let kindStr := strField msg "kind"
  let idStr := strField msg "id"
  if isWakeKind kindStr || idStr.startsWith "outcome:steward:" then
    none
  else
    let replyToRaw := strField msg "reply_to"
    let replyTo := if replyToRaw.isEmpty then none else some replyToRaw
    let project := strField msg "project"
    stewardFor { replyTo } project

/-- Coalesce duplicate pending wakes: enqueue only if no unprocessed wake for `w.steward` is already pending. -/
def shouldEnqueueWake (pendingStewards : List String) (w : WakeMessage) : Bool :=
  !(w.steward ∈ pendingStewards)

/-- Operating mode: shadow writes proposals only; live sends items to the pool. -/
inductive Mode where
  | shadow
  | live
  deriving DecidableEq, Repr

/-- Live queue and timer snapshot passed alongside `PlanState` into the steward step. -/
structure QueueSnapshot where
  planInputs : StewardPlan.Inputs
  period : Nat
  now : Nat
  deliberateQuiet : Bool

/-- Typed effects emitted by a steward wake step. -/
inductive Effect where
  /-- Shadow-mode proposal recorded in `steward_shadow_proposals` and oversight inbox; never sent to `pool`. -/
  | shadowProposal (action : StewardPlan.Action)
  /-- Live-mode submission to `pool` with `reply_to` attached to the steward. -/
  | sendToPool (entry : String) (files : List String) (addr : Addressing.Addressing)
  /-- Non-submit steward action (`plan`, `quiet`, `askOwner`, `proposeGoalChange`, `alert`). -/
  | stewardAction (action : StewardPlan.Action)
  /-- Re-post the steward's own delayed successor `timerWake` with visibility delay `delaySeconds`. -/
  | postDelayedWake (wake : WakeMessage) (delaySeconds : Nat)
  deriving DecidableEq, Repr

/-- Convert one `StewardPlan.Action` to a live-mode `Effect`, attaching `reply_to = steward` on `submit`. -/
def toLiveEffect (steward : String) : StewardPlan.Action → Effect
  | .submit entry files => .sendToPool entry files (attachSteward steward {})
  | a => .stewardAction a

/-- Pure steward step from `(mode, seenKeys, wake, planState, snapshot)` to `(newSeenKeys, effects)`.
    Reuses `StewardPlan.plan` directly; deduplicates wakes by `idempotencyKey`;
    always re-posts its delayed successor `timerWake` unless `deliberateQuiet = true` (or `period = 0`). -/
def stepWake (mode : Mode) (seen : List String) (w : WakeMessage) (_ps : PlanState.PlanState) (snap : QueueSnapshot) :
    List String × List Effect :=
  let key := w.idempotencyKey
  if decide (key ∈ seen) then
    (seen, [])
  else
    let actions := StewardPlan.plan snap.planInputs
    let planEffs := match mode with
      | .shadow => actions.map Effect.shadowProposal
      | .live => actions.map (toLiveEffect w.steward)
    let succEffs :=
      if snap.deliberateQuiet || snap.period == 0 then []
      else [.postDelayedWake (.timerWake w.steward snap.period (snap.now / snap.period + 1)) snap.period]
    (key :: seen, planEffs ++ succEffs)

/-! ## Theorems -/

/-- **A wake that arrives twice is idempotent**: the second arrival changes nothing and emits no effects. -/
theorem wake_idempotent (mode : Mode) (seen : List String) (w : WakeMessage) (ps : PlanState.PlanState)
    (snap : QueueSnapshot) (hnew : w.idempotencyKey ∉ seen) :
    let r1 := stepWake mode seen w ps snap
    stepWake mode r1.1 w ps snap = (r1.1, []) := by
  simp [stepWake, hnew]

/-- **Two `timerWake`s in the same `now / period` slot have the same `idempotencyKey`.** -/
theorem timerWake_same_slot_idempotent (s : String) (period t1 t2 : Nat) (hp : 0 < period)
    (hslot : t1 / period = t2 / period) (w1 w2 : WakeMessage)
    (h1 : mkTimerWake s period t1 = .ok w1) (h2 : mkTimerWake s period t2 = .ok w2) :
    w1.idempotencyKey = w2.idempotencyKey := by
  have hp0 : period ≠ 0 := Nat.ne_of_gt hp
  simp only [mkTimerWake, hp0, ↓reduceIte] at h1 h2
  cases h1; cases h2
  simp [WakeMessage.idempotencyKey, hslot]

/-- **The steward always re-posts its own successor wake unless it deliberately goes quiet.** -/
theorem successor_wake_posted (mode : Mode) (seen : List String) (w : WakeMessage) (ps : PlanState.PlanState)
    (snap : QueueSnapshot) (hnew : w.idempotencyKey ∉ seen)
    (hquiet : snap.deliberateQuiet = false) (hp : 0 < snap.period) :
    let nextW := WakeMessage.timerWake w.steward snap.period (snap.now / snap.period + 1)
    Effect.postDelayedWake nextW snap.period ∈ (stepWake mode seen w ps snap).2 ∧
    nextW.address.to = some w.steward ∧ nextW.address.replyTo = none := by
  have hp0 : (snap.period == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
  simp [stepWake, hnew, hquiet, hp0, WakeMessage.address, WakeMessage.steward]

/-- **In SHADOW mode, no action is ever a `sendToPool` (shadow proposals are only data).** -/
theorem shadow_never_sends_to_pool (seen : List String) (w : WakeMessage) (ps : PlanState.PlanState)
    (snap : QueueSnapshot) :
    ∀ e ∈ (stepWake .shadow seen w ps snap).2, ∀ entry files addr, e ≠ Effect.sendToPool entry files addr := by
  intro e he entry files addr hEq
  subst hEq
  unfold stepWake at he
  dsimp only at he
  split at he
  · cases he
  · dsimp only at he
    rcases List.mem_append.1 he with h1 | h2
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 h1
      cases ha
    · split at h2
      · cases h2
      · simp at h2

/-- **Attaching `reply_to` routes `outcomeReply` to the steward with no further `replyTo`.** -/
theorem attachSteward_routes_outcome (steward : String) (addr : Addressing.Addressing)
    (itemId : String) (gen : Nat) (kind : String) (atUs : Nat) :
    ∃ w, outcomeReply (attachSteward steward addr) itemId gen kind atUs = some w ∧
      w.steward = steward ∧ w.address.to = some steward ∧ w.address.replyTo = none := by
  refine ⟨.outcomeWake steward itemId gen kind atUs, ?_, rfl, rfl, rfl⟩
  simp [outcomeReply, attachSteward, Addressing.reply]

/-- **Every non-empty project gets an unconditional `outcomeWake` to `steward:<project>` when `reply_to` is absent.** -/
theorem implicit_steward_wake_unconditional (addr : Addressing.Addressing) (hno : addr.replyTo = none)
    (project itemId : String) (hproj : project ≠ "") (gen : Nat) (kind : String) (atUs : Nat) :
    outcomeWakeFor addr project itemId gen kind atUs =
      some (.outcomeWake (implicitSteward project) itemId gen kind atUs) := by
  have hne : project.isEmpty = false := by
    simp [hproj]
  simp [outcomeWakeFor, stewardFor, hno, hne]

/-- **Coalescing suppresses duplicate wakes when an unprocessed wake for the same steward is pending.** -/
theorem shouldEnqueueWake_coalesces (pending : List String) (w : WakeMessage) :
    shouldEnqueueWake pending w = false ↔ w.steward ∈ pending := by
  simp [shouldEnqueueWake]

/-- **Wake non-recursion**: a wake message can never trigger another wake. -/
theorem wakeFor_wakeAsMsg_none (w : WakeMessage) : wakeFor (wakeAsMsg w) = none := by
  cases w <;>
    simp +decide [wakeFor, wakeAsMsg, isWakeKind, strField, Json.mkObj, SMap.ofList, SMap.insert,
      SMap.insertEntry, SMap.empty, Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption,
      pure, Except.pure]

/-! ## Non-vacuity witnesses -/

def samplePlanState : PlanState.PlanState := ⟨[], [], [], [], [], []⟩

def sampleSnap : QueueSnapshot := ⟨StewardPlan.base, 60, 120, false⟩

def sampleWake : WakeMessage := .outcomeWake "steward-lung" "item-1" 1 "landed" 100

theorem witness_wake_idempotent :
    let r1 := stepWake .shadow [] sampleWake samplePlanState sampleSnap
    sampleWake.idempotencyKey ∉ ([] : List String) ∧
    r1.2 ≠ [] ∧
    stepWake .shadow r1.1 sampleWake samplePlanState sampleSnap = (r1.1, []) := by
  refine ⟨by decide, ?_, wake_idempotent .shadow [] sampleWake samplePlanState sampleSnap (by decide)⟩
  simp [stepWake, sampleWake, sampleSnap]

theorem witness_timerWake_same_slot :
    ∃ w1 w2, mkTimerWake "steward-lung" 60 120 = .ok w1 ∧
      mkTimerWake "steward-lung" 60 179 = .ok w2 ∧
      w1.idempotencyKey = w2.idempotencyKey := by
  exact ⟨.timerWake "steward-lung" 60 2, .timerWake "steward-lung" 60 2, rfl, rfl,
    timerWake_same_slot_idempotent "steward-lung" 60 120 179 (by decide) (by decide) _ _ rfl rfl⟩

theorem witness_successor_wake_posted :
    Effect.postDelayedWake (.timerWake "steward-lung" 60 3) 60 ∈
      (stepWake .shadow [] sampleWake samplePlanState sampleSnap).2 :=
  (successor_wake_posted .shadow [] sampleWake samplePlanState sampleSnap
    (by decide) rfl (by decide)).1

theorem witness_shadow_never_sends_to_pool :
    (Effect.shadowProposal (.submit "a" ["x"]) ∈ (stepWake .shadow [] sampleWake samplePlanState sampleSnap).2) ∧
    (∀ e ∈ (stepWake .shadow [] sampleWake samplePlanState sampleSnap).2,
      ∀ entry files addr, e ≠ Effect.sendToPool entry files addr) := by
  refine ⟨?_, shadow_never_sends_to_pool [] sampleWake samplePlanState sampleSnap⟩
  have hsub : StewardPlan.Action.submit "a" ["x"] ∈ StewardPlan.plan sampleSnap.planInputs := by
    rw [show sampleSnap.planInputs = StewardPlan.base from rfl, StewardPlan.witness_feed]
    decide
  simp only [stepWake, sampleWake, List.not_mem_nil, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, hsub, rfl⟩)

theorem witness_attachSteward_routes_outcome :
    outcomeReply (attachSteward "steward-lung" {}) "item-1" 1 "landed" 100 =
      some (.outcomeWake "steward-lung" "item-1" 1 "landed" 100) := by
  rfl

theorem witness_implicit_steward_wake :
    outcomeWakeFor {} "proj" "item-1" 1 "landed" 100 =
      some (.outcomeWake "steward:proj" "item-1" 1 "landed" 100) ∧
    shouldEnqueueWake [] (.outcomeWake "steward:proj" "item-1" 1 "landed" 100) = true ∧
    shouldEnqueueWake ["steward:proj"] (.outcomeWake "steward:proj" "item-2" 1 "landed" 101) = false := by
  decide +kernel

/-- Non-vacuity witness for `wakeFor_wakeAsMsg_none`: all four `WakeMessage` variants yield `none`,
    even when `project`/`reply_to` are present, whereas a regular work item yields its steward. -/
theorem witness_wakeFor_wakeAsMsg_none :
    wakeFor (wakeAsMsg (.outcomeWake "steward:proj" "item-1" 1 "landed" 100)) = none ∧
    wakeFor (wakeAsMsg (.timerWake "steward:proj" 60 2)) = none ∧
    wakeFor (wakeAsMsg (.askAnswered "steward:proj" "ask-1" "ans-1")) = none ∧
    wakeFor (wakeAsMsg (.wakeHint "steward:proj" "pool" "batch")) = none ∧
    wakeFor (Json.mkObj [("kind", .str "outcome_wake"), ("project", .str "proj"), ("reply_to", .str "steward_proj")]) = none ∧
    wakeFor (Json.mkObj [("id", .str "item-1"), ("project", .str "proj")]) = some "steward:proj" ∧
    wakeFor (Json.mkObj [("id", .str "item-1"), ("project", .str "proj"), ("reply_to", .str "steward_proj")]) = some "steward_proj" := by
  refine ⟨wakeFor_wakeAsMsg_none _, wakeFor_wakeAsMsg_none _, wakeFor_wakeAsMsg_none _,
    wakeFor_wakeAsMsg_none _, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Non-vacuity witness for `wake_idempotent` in `.live` mode (`toLiveEffect` attaches `reply_to` on `submit`). -/
example :
    let r1 := stepWake .live [] sampleWake samplePlanState sampleSnap
    sampleWake.idempotencyKey ∉ ([] : List String) ∧
    Effect.sendToPool "a" ["x"] (attachSteward "steward-lung" {}) ∈ r1.2 ∧
    stepWake .live r1.1 sampleWake samplePlanState sampleSnap = (r1.1, []) := by
  refine ⟨by decide, ?_, wake_idempotent .live [] sampleWake samplePlanState sampleSnap (by decide)⟩
  have hsub : StewardPlan.Action.submit "a" ["x"] ∈ StewardPlan.plan sampleSnap.planInputs := by
    rw [show sampleSnap.planInputs = StewardPlan.base from rfl, StewardPlan.witness_feed]
    decide
  simp only [stepWake, sampleWake, List.not_mem_nil, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, hsub, rfl⟩)

/-- Non-vacuity witness for `successor_wake_posted` when `deliberateQuiet = true` (no successor wake is posted). -/
example :
    let snapQuiet : QueueSnapshot := { sampleSnap with deliberateQuiet := true }
    (stepWake .shadow [] sampleWake samplePlanState snapQuiet).2 =
      [Effect.shadowProposal (.submit "a" ["x"]), Effect.shadowProposal (.submit "b" ["y"])] := by
  simp only [stepWake, sampleWake, sampleSnap, List.not_mem_nil, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.true_or, List.append_nil]
  rw [StewardPlan.witness_feed]
  rfl

/-- Non-vacuity witness for `implicit_steward_wake_unconditional` and `shouldEnqueueWake_coalesces`. -/
example :
    let addr : Addressing.Addressing := {}
    addr.replyTo = none ∧
    ("proj" : String) ≠ "" ∧
    outcomeWakeFor addr "proj" "item-1" 1 "landed" 100 =
      some (.outcomeWake (implicitSteward "proj") "item-1" 1 "landed" 100) ∧
    shouldEnqueueWake ["steward:proj"] (.outcomeWake "steward:proj" "item-2" 1 "landed" 101) = false := by
  refine ⟨rfl, by decide, ?_, (shouldEnqueueWake_coalesces ["steward:proj"] _).2 (by decide)⟩
  exact implicit_steward_wake_unconditional {} rfl "proj" "item-1" (by decide) 1 "landed" 100

end LungSpec.StewardWakes
