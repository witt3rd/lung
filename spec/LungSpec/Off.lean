import LungSpec.Handoff
import LungSpec.MemberPlan
import LungSpec.Turn
import LungSpec.Instances
import LungSpec.Provider
import LungSpec.Supervisor
/-! # The off switch is read where work starts, not only where a tick starts (the incident on chef: a steward leaked past a running tick)

`queue.off` was read once, at the start of a chief's tick; a tick already running, and the stewards it had started, never read it again. The owner's off switch
(`LUNG_QUEUE=off`, or the file `$LUNG_HOME/queue.off`) is now read at every **call boundary** (before a model call is sent) and at every **member spawn**; `lung-agent stop-all` is
the owner's stop to every member of a chief directory.

* **Off is one word** (`isOff`): the environment says `off`, or the file exists.
* **A call is refused when off, and only then** (`callGate_iff`): a typed `llmFailed` of the class `off` (`callGate_failed`); the call is not sent.
* **A refused call ends the turn and issues nothing further** (`off_ends_agent`, `off_ends_turn`, `off_no_call`): `off` is not retryable, so the agent fails with the kind
  `off` and its one effect is the report to its commissioner. So after the switch is set the model is asked for **at most the call already in flight**: the next boundary
  refuses and the agent stops; a failure of kind `off` is never restarted (`supervise_off_escalates`).
* **`stop-all` reaches exactly the unretired running members below the directory** (`mem_stopTargets_iff`, `stopTargets_reachable`: each is one a plain `stop` reaches).
* **No member starts when off** (`spawnAllowed_off`): a verb that would start a process is refused whole, before any of its effects (`spawnRefusal`); when on, the gate changes
  nothing (`spawnAllowed_on`, `spawnAllowed_none`).

Not proved: that the handler reads the file and the environment as `isOff` is given them and asks the gate at every boundary (one `if let` in `callModel`, one `if` in each spawn
path; the incident test runs the shape end to end), and that the provider request already in flight ends (its own timeout bounds it). -/
namespace LungSpec.Off
open LungSpec LungSpec.System LungSpec.Instances

/-! ### The word -/

/-- The off switch: `LUNG_QUEUE=off`, or the file `$LUNG_HOME/queue.off` exists. -/
def isOff (queueEnv : Option String) (offFile : Bool) : Bool := queueEnv == some "off" || offFile

theorem isOff_other (v : String) (h : v ≠ "off") : isOff (some v) false = false := by simp [isOff, h]

/-! ### The call boundary -/

/-- The words printed for a call the off switch refused. -/
def offSay : String := "[core] the off switch is set (LUNG_QUEUE=off or queue.off): the call is not sent (off)"

/-- The event a refused call is answered with: the class `off`, no wait asked for. -/
def callEvent : SEvent := .llmFailed ⟨.off, none⟩

/-- **The call boundary**: when off, the refusal (the line printed and the event); when on, nothing. -/
def callGate (off : Bool) : Option (String × SEvent) := if off then some (offSay, callEvent) else none

theorem callGate_iff (off : Bool) : (callGate off).isSome = true ↔ off = true := by
  unfold callGate; cases off <;> simp

theorem callGate_failed (off : Bool) (x : String × SEvent) (h : callGate off = some x) : x.2 = .llmFailed ⟨.off, none⟩ := by
  unfold callGate at h; split at h
  · simp at h; subst h; rfl
  · simp at h

theorem callGate_off : callGate true = some (offSay, callEvent) := rfl
theorem callGate_on : callGate false = none := rfl

/-- `off` is never retried and never walks the provider chain: the owner said stop. -/
theorem off_not_retryable : ProviderClass.off.retryable = false := rfl
theorem off_not_walking : ProviderClass.off.walksChain = false := rfl
/-- The kind the refusal is reported as, and not the restartable `provider`. -/
theorem off_kind : ProviderClass.off.kind = .off := rfl
theorem off_not_provider : FailureKind.off ≠ .provider := by decide
/-- A supervisor never restarts a member that stopped for `off`. -/
theorem supervise_off_escalates (m u : Nat) : supervise m u .off = .escalate := permanent_never_restarted m u .off off_not_provider

/-- **A refused call ends the agent, and no call follows.** An agent waiting for its call (not cancelled, which would end it `interrupted`) that is answered with the off
refusal fails with the kind `off`, and the one effect is the report to its commissioner. -/
theorem off_ends_agent (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    agentStep k s (.sys (.llmFailed ⟨.off, r⟩)) = s.failWith .off s.parent := by
  simp [agentStep, hp, hc, ProviderClass.retryable, ProviderClass.kind]

theorem off_ends_agentH (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    agentStepH k s (.sys (.llmFailed ⟨.off, r⟩)) = s.failWith .off s.parent := by
  have h : ¬ overflowApplies s ⟨.off, r⟩ := by simp [overflowApplies]
  simp [agentStepH, h, off_ends_agent k s r hp hc]

/-- **The turn after a refused call asks for nothing more**: the agent is `failed`, and no effect is a model call (the report to the commissioner is the only effect). -/
theorem off_ends_turn (p : Profile) (t : Turn) (r : Option Nat) (hh : t.held = none) (hp : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = false) :
    (turnStep p t (.llmFailed ⟨.off, r⟩)).1.agent.phase = .failed ∧
    ∀ x ∈ (turnStep p t (.llmFailed ⟨.off, r⟩)).2, ∀ q, x ≠ .callLlm q := by
  simp only [turnStep, hh, Option.isSome_none, Bool.false_eq_true, ite_false, delegate, off_ends_agentH _ _ r hp hc, Agent.failWith]
  refine ⟨trivial, ?_⟩
  intro x hx q
  simp [liftEff] at hx
  subst hx
  simp

theorem off_no_call (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    ∀ x ∈ (agentStep k s (.sys (.llmFailed ⟨.off, r⟩))).2, ∀ q, x ≠ .callLlm q := by
  rw [off_ends_agent k s r hp hc]
  intro x hx q
  simp [Agent.failWith] at hx
  subst hx
  simp

/-! ### The spawn boundary -/

/-- May a verb that would start `starts` members go on? Not when the switch is set and it would start one. -/
def spawnAllowed (off : Bool) (starts : Nat) : Bool := !off || starts == 0

/-- The words of a refused spawn: bracketed like every refusal, naming the verb; nothing was started and nothing was recorded. -/
def spawnRefusal (verb : String) : String :=
  "[refused: the off switch is set (LUNG_QUEUE=off or queue.off): " ++ verb ++ " would start a member, so it did nothing; the owner lifts the switch]"

theorem spawnAllowed_off (n : Nat) (h : 0 < n) : spawnAllowed true n = false := by
  simp [spawnAllowed]; omega

theorem spawnAllowed_on (n : Nat) : spawnAllowed false n = true := by simp [spawnAllowed]
theorem spawnAllowed_none (off : Bool) : spawnAllowed off 0 = true := by simp [spawnAllowed]

theorem spawnRefusal_names (v : String) : ∃ x y, spawnRefusal v = x ++ v ++ y :=
  ⟨"[refused: the off switch is set (LUNG_QUEUE=off or queue.off): ", " would start a member, so it did nothing; the owner lifts the switch]", by
    simp only [spawnRefusal, String.append_assoc]⟩

/-! ### The spawn boundary, on the two plans that start members

`spawnAllowed` says when a verb that would start members may go on. The two handlers that start processes (the steward's `Fleet.carry` and the chief's `Chief.call`) used to branch on
it themselves; they now take the gated plan and carry it out as it stands, so the decision is the spec's and the handler has none to make.

* **A steward's call** (`fleetGate`): a plan that would start a process is answered, when the switch is set, with the spec's refusal text instead (`fleetGate_off`): its save, sync, kills
  and inbox note go with it, so nothing is recorded for a member that never started. Every other plan, and every text, is untouched (`fleetGate_on`, `fleetGate_no_start`).
* **A chief's verb** (`chiefGate`): the same for a plan with a `start`: only its reply stays, shown as the refusal, and no effect remains (`chiefGate_off`, `chiefGate_on`), the reply
  itself untouched (`chiefGate_reply`) and a plan that starts nothing left exactly as it is (`chiefGate_no_start`).

Both gates read only how many processes a plan starts (`MemberPlan.Proc`) and the plan record itself (`MemberPlan.Plan`, generic in its reply, state, record and note priority):
nothing the fleet proves about its own door or plan is used, so this module imports no fleet. -/

/-- **A call, gated**: a plan that would start a process is answered, when the switch is set, with the spec's refusal text instead; every other plan, and every text, is
whatever the call's own door made of it. What the gate is given: the words of a text, or the processes a plan starts (the door says which; a plan starts none when it is a text). -/
def fleetGate (off : Bool) (name : String) (e : String ⊕ (List MemberPlan.Proc)) : String ⊕ (List MemberPlan.Proc) :=
  match e with
  | .inl s => .inl s
  | .inr ps => if spawnAllowed off ps.length then e else .inl (spawnRefusal name)

theorem fleetGate_off (name : String) (ps : List MemberPlan.Proc) (h : 0 < ps.length) : fleetGate true name (.inr ps) = .inl (spawnRefusal name) := by
  simp [fleetGate, spawnAllowed_off _ h]

theorem fleetGate_on (name : String) (e : String ⊕ (List MemberPlan.Proc)) : fleetGate false name e = e := by
  cases e <;> simp [fleetGate, spawnAllowed_on]

/-- Whatever the gate lets through as a plan starts nothing when the switch is set. -/
theorem fleetGate_no_start (off : Bool) (name : String) (e : String ⊕ (List MemberPlan.Proc)) (ps : List MemberPlan.Proc)
    (h : fleetGate off name e = .inr ps) : off = true → ps = [] := by
  intro ho
  subst ho
  cases e with
  | inl s => simp [fleetGate] at h
  | inr qs =>
    by_cases hq : qs = []
    · simp [fleetGate, spawnAllowed, hq] at h
      exact h
    · simp [fleetGate, spawnAllowed, hq] at h

variable {Reply State Rec Prio : Type}

/-- The chief's verb, gated: a plan that starts a member is, when the switch is set, only its reply shown as the refusal. -/
def chiefGate (off : Bool) (name : String) (p : MemberPlan.Plan Reply State Rec Prio) : MemberPlan.Plan Reply State Rec Prio :=
  if spawnAllowed off p.start.isSome.toNat then p else { reply := p.reply, shown := some (spawnRefusal name) }

theorem chiefGate_on (name : String) (p : MemberPlan.Plan Reply State Rec Prio) : chiefGate false name p = p := by
  simp [chiefGate, spawnAllowed_on]

theorem chiefGate_off (name : String) (p : MemberPlan.Plan Reply State Rec Prio) (h : p.start.isSome = true) :
    (chiefGate true name p).start = none ∧ (chiefGate true name p).save = none ∧ (chiefGate true name p).sync = none ∧ (chiefGate true name p).inbox = none ∧
    (chiefGate true name p).shown = some (spawnRefusal name) := by
  have h1 : spawnAllowed true p.start.isSome.toNat = false := spawnAllowed_off _ (by simp [h])
  simp [chiefGate, h1]

/-- **The gate leaves the plan's reply alone**: a plan still carries the reply the verb gave (only what it shows changes). -/
theorem chiefGate_reply (off : Bool) (name : String) (p : MemberPlan.Plan Reply State Rec Prio) : (chiefGate off name p).reply = p.reply := by
  simp only [chiefGate]; split <;> rfl

/-- **The gate adds nothing to a plan that starts nothing**, whatever the switch says. -/
theorem chiefGate_no_start (off : Bool) (name : String) (p : MemberPlan.Plan Reply State Rec Prio) (h : p.start = none) : chiefGate off name p = p := by
  simp [chiefGate, h, spawnAllowed_none]

/-! ### `stop-all` -/

/-- The directory with no trailing slashes, and a slash: what a path must start with to be below it. -/
def dirPrefix (dir : String) : String := (dir.dropEndWhile (· == '/')).toString ++ "/"

/-- Is the journal at or below this directory? -/
def underDir (dir journal : String) : Bool := journal.startsWith (dirPrefix dir)

/-- A journal written below the directory is below it. (That a sibling whose name only begins like the directory's, `/c/lung2` for `/c/lung`, is not below it, is pinned by
the golden in `Lung.OffCheck`: the strings' prefix test has no kernel-reducible form.) -/
theorem underDir_below (dir rest : String) : underDir dir (dirPrefix dir ++ rest) = true := by simp [underDir]

/-- **The members `stop-all` stops**: every listed instance whose lock is held (running), that the owner has not retired, and whose journal is under `dir`. -/
def stopTargets (dir : String) (retired : String → Bool) (rows : Rows) : List Instance :=
  rows.filterMap fun (i, live) => if live && !retired i.id && underDir dir i.journal then some i else none

theorem mem_stopTargets_iff (dir : String) (retired : String → Bool) (rows : Rows) (i : Instance) :
    i ∈ stopTargets dir retired rows ↔ (i, true) ∈ rows ∧ retired i.id = false ∧ underDir dir i.journal = true := by
  unfold stopTargets
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨j, l, hm, h⟩
    by_cases hc : (l && !retired j.id && underDir dir j.journal) = true
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨hl, hr⟩, hu⟩ := hc
      subst hl
      exact ⟨hm, hr, hu⟩
    · simp [hc] at h
  · rintro ⟨hm, hr, hu⟩
    exact ⟨i, true, hm, by simp [hr, hu]⟩

/-- A retired member is never stopped, and nor is one that is not running (nothing to stop: `stop` would refuse it). -/
theorem stopTargets_retired (dir : String) (retired : String → Bool) (rows : Rows) (i : Instance) (h : retired i.id = true) :
    i ∉ stopTargets dir retired rows := by
  intro hi
  have := ((mem_stopTargets_iff dir retired rows i).mp hi).2.1
  simp [h] at this

theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => absurd hx (by simp)
  | a :: l, hn, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 : ∀ z ∈ l, f a ≠ f z := fun z hz => fun e => hn.1 (e ▸ List.mem_map_of_mem hz)
    rcases List.mem_cons.mp hx with ex | ex <;> rcases List.mem_cons.mp hy with ey | ey
    · rw [ex, ey]
    · subst ex; exact absurd hxy (h1 y ey)
    · subst ey; exact absurd hxy.symm (h1 x ex)
    · exact nodup_map_inj f l hn.2 x ex y ey hxy

/-- Every member `stop-all` stops is one a plain `stop` of its id would reach, when ids are distinct (the index's own: `pickId_safe`). -/
theorem stopTargets_reachable (dir : String) (retired : String → Bool) (rows : Rows) (hn : (rows.map (·.1.id)).Nodup) (i : Instance)
    (h : i ∈ stopTargets dir retired rows) : stopVerdict rows i.id = .send i.inbox := by
  have hm := ((mem_stopTargets_iff dir retired rows i).mp h).1
  rw [stopVerdict_send_iff]
  refine ⟨i, ?_, rfl⟩
  have hf : (rows.find? (·.1.id == i.id)).isSome = true := List.find?_isSome.mpr ⟨(i, true), hm, by simp⟩
  obtain ⟨⟨j, l⟩, hj⟩ := Option.isSome_iff_exists.mp hf
  have hjm := List.mem_of_find?_eq_some hj
  have hjp := List.find?_some hj
  simp only [beq_iff_eq] at hjp
  have : (j, l) = (i, true) := by
    exact nodup_map_inj (fun r => r.1.id) rows hn _ hjm _ hm hjp
  rw [hj, this]

/-- The words `stop-all` prints: how many members it stopped, and which. -/
def stopAllSay (ids : List String) : String :=
  s!"stop requested for {ids.length} member(s){if ids.isEmpty then "" else ": " ++ ", ".intercalate ids}"

theorem stopAllSay_empty : stopAllSay [] = "stop requested for 0 member(s)" := rfl

end LungSpec.Off
