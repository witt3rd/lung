import LeanJson.Compat
import LungSpec.HostDrive
import LungSpec.InboxIntake
import LungSpec.ProcProgress
/-! # What the interpreter's handlers decide, as functions (decision 0007: the driver performs, the spec decides; glue D1b)

`Interp.poll`, `runGate` and `runCall` performed the machine's actions, and also decided inside: which listed inbox items are only acknowledged and which are admitted
(with the note the agent reads and the line the log prints), what the verifier's verdict is as an event, what a call's result is as an event, which tool a call
names, whether a workspace changed, and how the header's text is read. All of that is here, pure and total; the handlers read the world (the inbox, the store, git, the
jail) and write it (acknowledge, store, print), and do nothing else.

* **The inbox** (`ackIds`, `admits`, `seenAfter`, `pollEvent`): an item whose id is recorded is acknowledged and never admitted (`ackIds_mem`, `ack_not_admitted`);
  what is admitted is `intake` over the items (`admits_item`), so each id once (`admitIds_nodup`), in order, and **once admitted its id is recorded and listing the same items
  again admits nothing** (`admits_idempotent`); a note stored is the agent's event on the item's channel, journaled with the item's id (`pollEvent_ref`), a stop is a cancel
  (`pollEvent_stop`), a failed store admits nothing (`pollEvent_failure`).
* **The gate** (`gatePlan`, `gateDone`): a pass is `gateDone true 0 0` and says "passed"; a refusal stores its feedback and is `gateDone false h n` over the stored text
  (`gateDone_refused_ref`), `gateDone false 0 0` if the store failed (`gateDone_refused_failure`); what is said is the feedback's first hundred characters.
* **A call** (`callDone`, `toolSlot`): the answer is paired by the call's id (`callDone_id`); it is `ok n` only if the port ran and the result was stored
  (`callDone_ok_iff`); the port a call names is the tool's number less one (`toolSlot_lt`).
* **The header** (`limitsOfHeader`): text that is not JSON is not a limits record (`limitsOfHeader_unparseable`); otherwise the record's own reader decides.

What is **not** proved: that the handlers call these in the order given; the inbox, the store and the jail themselves. `Lung.InterpPlanCheck` pins every word and
every case against the handler code they replaced. -/
namespace LungSpec.InterpPlan
open LeanJson.Compat LungSpec LungSpec.System

/-! ## The inbox -/

/-- The listed ids that are already recorded: acknowledged, never delivered (a crash took the acknowledgement after the record). -/
def ackIds (seen : List String) (ids : List String) : List String := ids.filter (fun i => decide (i ∈ seen))

theorem ackIds_mem (seen ids : List String) (i : String) : i ∈ ackIds seen ids ↔ i ∈ ids ∧ i ∈ seen := by
  simp [ackIds]

/-- An item to take in: what it asks (by its id) and the text it carries. -/
structure Admit where
  item : InboxItem
  text : String

/-- The text of the first listing of an id. -/
def textOf (items : List (String × String)) (id : String) : String := ((items.find? (·.1 == id)).map (·.2)).getD ""

/-- The items to take in now, from the listing `(id, text)`: `intake`'s choice (first of each id not yet recorded, in order), each with the text it was first listed with. -/
def admits (seen : List String) (items : List (String × String)) : List Admit :=
  (intake seen (items.map (fun it => pollItem it.1))).map fun m => ⟨m, textOf items m.id⟩

/-- The ids admitted. -/
def admitIds (seen : List String) (items : List (String × String)) : List String := (admits seen items).map (·.item.id)

/-- **It is `intake`.** What is admitted, as items, is the proved decision over the listing. -/
theorem admits_item (seen : List String) (items : List (String × String)) :
    (admits seen items).map (·.item) = intake seen (items.map (fun it => pollItem it.1)) := by
  simp [admits, Function.comp_def]

theorem admitIds_eq (seen : List String) (items : List (String × String)) :
    admitIds seen items = (intake seen (items.map (fun it => pollItem it.1))).map (·.id) := by
  rw [← admits_item seen items]
  simp [admitIds]

/-- No id is admitted twice. -/
theorem admitIds_nodup (seen : List String) (items : List (String × String)) : (admitIds seen items).Nodup := by
  rw [admitIds_eq]; exact intake_nodup _ seen

/-- Nothing already recorded is admitted. -/
theorem admitIds_fresh (seen : List String) (items : List (String × String)) : ∀ i ∈ admitIds seen items, i ∉ seen := by
  intro i hi
  rw [admitIds_eq] at hi
  simp only [List.mem_map] at hi
  obtain ⟨o, ho, rfl⟩ := hi
  exact intake_fresh _ seen o ho

/-- **An item is either acknowledged as recorded or admitted, never both.** -/
theorem ack_not_admitted (seen ids : List String) (items : List (String × String)) (i : String) (h : i ∈ ackIds seen ids) : i ∉ admitIds seen items := by
  intro hi
  exact admitIds_fresh seen items i hi ((ackIds_mem seen ids i).1 h).2

/-- What is admitted is listed: nothing is invented. -/
theorem admitIds_listed (seen : List String) (items : List (String × String)) : ∀ i ∈ admitIds seen items, i ∈ items.map (·.1) := by
  intro i hi
  rw [admitIds_eq] at hi
  simp only [List.mem_map] at hi
  obtain ⟨o, ho, rfl⟩ := hi
  have := (intake_sublist _ seen).subset ho
  simp only [List.mem_map] at this ⊢
  obtain ⟨it, hit, rfl⟩ := this
  exact ⟨it, hit, rfl⟩

/-- The ids recorded after a poll: the admitted ones, in front. -/
def seenAfter (seen : List String) (items : List (String × String)) : List String := admitIds seen items ++ seen

/-- **Exactly once.** Once the admitted ids are recorded, listing the same items again admits nothing. -/
theorem admits_idempotent (seen : List String) (items : List (String × String)) : admits (seenAfter seen items) items = [] := by
  have h := admits_item (seenAfter seen items) items
  have h2 : intake (seenAfter seen items) (items.map (fun it => pollItem it.1)) = [] := by
    rw [seenAfter, admitIds_eq]; exact intake_idempotent _ seen
  rw [h2] at h
  simpa using h

/-- The note the agent reads for an admitted item. -/
def Admit.note (a : Admit) : String := itemNote a.item.kind a.text

/-- The line the log prints for it. -/
def Admit.log (a : Admit) : String := "[" ++ itemLabel a.item.kind ++ "] " ++ a.item.id ++ ": " ++ a.text.take 100

/-- The event an admitted item becomes once its note is stored (cap: the agent's admission cap), with the id it is journaled under; a failed store admits nothing. -/
def pollEvent (cap : Nat) (a : Admit) : Payload → Option (SEvent × Option String)
  | .ref h n => some (inboxEvent cap a.item h n, some a.item.id)
  | .failure _ => none

theorem pollEvent_ref (cap : Nat) (a : Admit) (h n : Nat) : pollEvent cap a (.ref h n) = some (inboxEvent cap a.item h n, some a.item.id) := rfl

theorem pollEvent_failure (cap : Nat) (a : Admit) (k : FailureKind) : pollEvent cap a (.failure k) = none := rfl

/-- **A stop request is a cancel, journaled with its id.** -/
theorem pollEvent_stop (cap : Nat) (a : Admit) (hk : a.item.kind = .stop) (h n : Nat) :
    pollEvent cap a (.ref h n) = some (.cancel, some a.item.id) := by
  simp [pollEvent, inboxEvent, hk]

/-! ## The gate -/

/-- What the verifier's verdict makes the handler do: print a line, and store the feedback of a refusal (out of line, excerpted). -/
structure GatePlan where
  say : String
  store : Option String

/-- The plan for a verdict (`none`: the finish may stand; `some msg`: it is refused with `msg`). -/
def gatePlan : Option String → GatePlan
  | none => ⟨"[gate] passed", none⟩
  | some msg => ⟨"[gate] refused: " ++ msg.take 100, some msg⟩

/-- The event the machine is given: the verdict and where the feedback was stored. -/
def gateDone : Option String → Option Payload → SEvent
  | none, _ => .gateDone true 0 0
  | some _, some (.ref h n) => .gateDone false h n
  | some _, _ => .gateDone false 0 0

theorem gateDone_pass (st : Option Payload) : gateDone none st = .gateDone true 0 0 := by cases st <;> rfl

theorem gateDone_refused_ref (msg : String) (h n : Nat) : gateDone (some msg) (some (.ref h n)) = .gateDone false h n := rfl

theorem gateDone_refused_failure (msg : String) (k : FailureKind) : gateDone (some msg) (some (.failure k)) = .gateDone false 0 0 := rfl

theorem gateDone_refused_unstored (msg : String) : gateDone (some msg) none = .gateDone false 0 0 := rfl

/-- **Only a refusal is stored, and what is stored is the feedback.** -/
theorem gatePlan_store (v : Option String) : (gatePlan v).store = v := by cases v <;> rfl

/-- **The event says pass exactly when the verdict is a pass**, whatever the store did. -/
theorem gateDone_pass_iff (v : Option String) (st : Option Payload) : (∃ h n, gateDone v st = .gateDone true h n) ↔ v = none := by
  rcases v with _ | msg
  · cases st <;> simp [gateDone]
  · rcases st with _ | p
    · simp [gateDone]
    · cases p <;> simp [gateDone]

/-- The text the verifier checks: the reply's stored text, nothing for a failed reply. -/
def replyText (store : Array String) : Payload → String
  | .ref h _ => store[h]!
  | .failure _ => ""

/-- The command the verify check runs in the jail (the handler passes the string to the jail's `strike`). (Legacy fixed-cap form; kept until `Lung.Interp` switches to `gateWatchedCommand`.) -/
def gateCommand (cmd : String) : String := "sh(" ++ toString (repr cmd) ++ ", timeout=900)"

/-- **The `ProcProgress`-watched verify command**: runs `sh(<cmd>)` in the jail without a hardcoded `timeout=900` cap. -/
def gateWatchedCommand (cmd : String) : String := "sh(" ++ toString (repr cmd) ++ ")"

/-- The `ProcProgress` command kind for verifier gate checks. -/
def gateKind : ProcProgress.Kind := .gate

/-- Whether the `ProcProgress` judge is due to be asked for a running verify check. -/
def gateDue (h : List ProcProgress.Sample) (wallMs : Option Nat) (w : ProcProgress.Watch) (elapsed : Nat) : Bool :=
  ProcProgress.due h gateKind wallMs w.asked elapsed

/-- Step the verify check's `ProcProgress` watch on one judge reply: waits on `progressing`, `unavailable`, or the first `stuck`; ends only on two consecutive `stuck` answers. -/
def gateStep (w : ProcProgress.Watch) (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) :
    ProcProgress.Watch × ProcProgress.Action :=
  ProcProgress.step w (ProcProgress.answerOf t js)

theorem gateWatchedCommand_no_timeout (cmd : String) :
    gateWatchedCommand cmd = "sh(" ++ toString (repr cmd) ++ ")" := rfl

theorem gateStep_unavailable_waits (w : ProcProgress.Watch) (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (h : ProcProgress.answerOf t js = .unavailable) : (gateStep w t js).2 = .waitMore := by
  simp [gateStep, h, ProcProgress.step_unavailable_waits]

theorem gateStep_one_stuck_waits (asked : Nat) (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (h : ProcProgress.answerOf t js = .stuck) :
    (gateStep { consecutiveStuck := 0, asked } t js).2 = .waitMore := by
  simp [gateStep, h, ProcProgress.step_one_stuck_waits]

theorem gateStep_two_stuck_ends (w : ProcProgress.Watch) (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (hw : w.consecutiveStuck ≥ 1) (h : ProcProgress.answerOf t js = .stuck) :
    (gateStep w t js).2 = .endTimedOut := by
  simp [gateStep, h, ProcProgress.step_two_stuck_ends w hw]

/-- Non-vacuity witnesses for `gateWatchedCommand` and `gateStep`. -/
example : gateWatchedCommand "scripts/tier1.sh" = "sh(" ++ toString (repr "scripts/tier1.sh") ++ ")" := rfl
example :
    let jsStuck := [(ProcProgress.key, Judge.Judgment.answer 50)]
    let (w1, a1) := gateStep {} Judge.Thresholds.default jsStuck
    let (_w2, a2) := gateStep w1 Judge.Thresholds.default jsStuck
    a1 = .waitMore ∧ w1.consecutiveStuck = 1 ∧ a2 = .endTimedOut := by
  decide +kernel
example : (gateStep {} Judge.Thresholds.default [(ProcProgress.key, .failed)]).2 = .waitMore := by
  decide +kernel

/-- What a verify check answers when there is no jail to run it in. -/
def noJail : (Bool × String) := (false, "[no jail to run the verify command in]")

/-- Did the workspace change? `git status --porcelain` printed something. -/
def changedOf (porcelain : String) : Bool := !porcelain.trimAscii.isEmpty

theorem changedOf_iff (s : String) : changedOf s = true ↔ s.trimAscii.isEmpty = false := by simp [changedOf]

theorem noJail_refuses : noJail.1 = false := rfl

/-! ## A call -/

/-- The port a call names: tool numbers count from one. -/
def toolSlot (tool : ToolName) : Nat := tool - 1

theorem toolSlot_lt (tool n : Nat) (h1 : 1 ≤ tool) (h2 : tool ≤ n) : toolSlot tool < n := by
  unfold toolSlot; omega

theorem toolSlot_succ (k : Nat) : toolSlot (k + 1) = k := by simp [toolSlot]

/-- The answer to a call, once its result is stored (or not): paired by the call's id; `ok n` only when the port ran and the text is stored. -/
def callDone (c : ToolCall) (ran : Bool) : Payload → SEvent
  | .ref h n => .toolDone ⟨c.id, if ran then .ok n else .failed⟩ h n
  | .failure _ => .toolDone ⟨c.id, .failed⟩ 0 0

/-- The line the log prints for a call that ran. -/
def callLine (port : String) (id len : Nat) : String := "[core] " ++ port ++ " call " ++ toString id ++ " -> " ++ toString len ++ " chars"

theorem callDone_id (c : ToolCall) (ran : Bool) (p : Payload) : ∃ h n, ∃ o, callDone c ran p = .toolDone ⟨c.id, o⟩ h n := by
  cases p <;> simp [callDone]

theorem callDone_ok_iff (c : ToolCall) (ran : Bool) (p : Payload) (m : Nat) :
    (∃ h n, callDone c ran p = .toolDone ⟨c.id, .ok m⟩ h n) ↔ (ran = true ∧ ∃ h, p = .ref h m) := by
  cases p <;> cases ran <;> simp [callDone]

theorem callDone_failure (c : ToolCall) (ran : Bool) (k : FailureKind) : callDone c ran (.failure k) = .toolDone ⟨c.id, .failed⟩ 0 0 := rfl

/-! ## The header -/

/-- The limits a journal's header text holds, by the record's own reader (`ofJson`); text that is not JSON holds none. -/
def limitsOfHeader {L : Type} (ofJson : Json → Option L) (hj : String) : Option L := (Json.parse hj).toOption.bind ofJson

theorem limitsOfHeader_unparseable {L : Type} (ofJson : Json → Option L) (hj : String) (e : String) (h : Json.parse hj = .error e) :
    limitsOfHeader ofJson hj = none := by
  simp [limitsOfHeader, h, Except.toOption]

theorem limitsOfHeader_ok {L : Type} (ofJson : Json → Option L) (hj : String) (j : Json) (h : Json.parse hj = .ok j) :
    limitsOfHeader ofJson hj = ofJson j := by
  simp [limitsOfHeader, h, Except.toOption]

end LungSpec.InterpPlan
