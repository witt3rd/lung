import LungSpec.Handoff
import LungSpec.Turn
import LungSpec.Instances
import LungSpec.Provider
import LungSpec.Supervisor
/-! # The off switch is read where work starts, not only where a tick starts (the incident on chef: a steward leaked past a running tick)

`queue.off` was read once, at the start of a chief's tick; a tick already running, and the stewards it had started, never read it again. The owner's off switch
(the file `$LUNG_HOME/queue.off`) is now read at every **call boundary** (before a model call is sent) and at every **member spawn**; `lung-agent stop-all` is
the owner's stop to every member of a chief directory.

* **Off is the file** (`isOff`): `$LUNG_HOME/queue.off` exists.
* **A call is refused when off, and only then** (`callGate_iff`): a typed `llmFailed` of the class `off` (`callGate_failed`); the call is not sent.
* **A refused call ends the turn and issues nothing further** (`off_ends_agent`, `off_ends_turn`, `off_no_call`): `off` is not retryable, so the agent fails with the kind
  `off` and its one effect is the report to its commissioner. So after the switch is set the model is asked for **at most the call already in flight**: the next boundary
  refuses and the agent stops; a failure of kind `off` is never restarted (`supervise_off_escalates`).
* **`stop-all` reaches exactly the unretired running members below the directory** (`mem_stopTargets_iff`, `stopTargets_reachable`: each is one a plain `stop` reaches).
* **No member starts when off** (`spawnAllowed_off`): a verb that would start a process is refused whole, before any of its effects (`spawnRefusal`); when on, the gate changes
  nothing (`spawnAllowed_on`, `spawnAllowed_none`).

Not proved: that the handler reads the file as `isOff` is given it and asks the gate at every boundary (one `if let` in `callModel`, one `if` in each spawn
path; the incident test runs the shape end to end), and that the provider request already in flight ends (its own timeout bounds it).
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.Off
open LungSpec LungSpec.System LungSpec.Instances

/-! ### The word -/

/-- The off switch: the file `$LUNG_HOME/queue.off` exists. -/
def isOff (offFile : Bool) : Bool := offFile

/-! ### The call boundary -/

/-- The words printed for a call the off switch refused. -/
def offSay : String := "[core] the off switch is set (queue.off): the call is not sent (off)"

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
  "[refused: the off switch is set (queue.off): " ++ verb ++ " would start a member, so it did nothing; the owner lifts the switch]"

theorem spawnAllowed_off (n : Nat) (h : 0 < n) : spawnAllowed true n = false := by
  simp [spawnAllowed]; omega

theorem spawnAllowed_on (n : Nat) : spawnAllowed false n = true := by simp [spawnAllowed]
theorem spawnAllowed_none (off : Bool) : spawnAllowed off 0 = true := by simp [spawnAllowed]

theorem spawnRefusal_names (v : String) : ∃ x y, spawnRefusal v = x ++ v ++ y :=
  ⟨"[refused: the off switch is set (queue.off): ", " would start a member, so it did nothing; the owner lifts the switch]", by
    simp only [spawnRefusal, String.append_assoc]⟩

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


/-! ### Non-vacuity witnesses -/

private def sampleProfile : Profile where
  id := 1
  reg := { known := fun _ => true, valid := fun _ _ => true }
  rules := []
  route := 0
  limits := { window := 1000, reserve := 10, admitCap := 100, followCap := 4, budget := 100, spendCap := 1000, turnsPerMin := 60, quotaPerHour := 1000 }
  memoryScope := 0
  finishTool := 1
  kids := []
  gateRounds := 0

private def sampleAgent : Agent :=
  { agentInit sampleProfile with phase := .awaitLlm, cancelled := false }

private def sampleTurn : Turn :=
  { agent := sampleAgent, held := none }

private def sampleInstActive : Instance :=
  { id := "crew-1", role := "crew", journal := dirPrefix "/c/lung" ++ "j1", inbox := "/c/lung/in1", started := 10 }

private def sampleInstRetired : Instance :=
  { id := "crew-2", role := "crew", journal := "/c/lung/j2", inbox := "/c/lung/in2", started := 11 }

private def sampleRows : Rows :=
  [(sampleInstActive, true), (sampleInstRetired, true)]

/-- Non-vacuity for `callGate_iff`, `callGate_failed`, `off_ends_agent`, `off_ends_agentH`, `off_ends_turn`, and `off_no_call`:
    when `off = true`, `callGate` emits `some (offSay, callEvent)`, which moves an awaiting uncancelled `Agent`/`Turn` to `.failed` with no `.callLlm` effect. -/
example : (callGate true).isSome = true ∧
    callGate true = some (offSay, callEvent) ∧
    sampleAgent.phase = .awaitLlm ∧
    sampleAgent.cancelled = false ∧
    sampleTurn.held = none ∧
    (turnStep sampleProfile sampleTurn (.llmFailed ⟨.off, none⟩)).1.agent.phase = .failed ∧
    (∀ x ∈ (agentStep (fun _ => false) sampleAgent (.sys (.llmFailed ⟨.off, none⟩))).2, ∀ q, x ≠ .callLlm q) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact off_no_call (fun _ => false) sampleAgent none rfl rfl

/-- Non-vacuity for `spawnAllowed_off`: `0 < 1` and `spawnAllowed true 1 = false`. -/
example : (0 : Nat) < 1 ∧ spawnAllowed true 1 = false := ⟨by decide, rfl⟩

/-- Non-vacuity for `mem_stopTargets_iff`, `stopTargets_retired`, `nodup_map_inj`, and `stopTargets_reachable`:
    an unretired live instance under `/c/lung` is selected by `stopTargets`, a retired one is excluded, and `stopVerdict` reaches the selected one. -/
example : (sampleRows.map (·.1.id)).Nodup ∧
    underDir "/c/lung" sampleInstActive.journal = true ∧
    sampleInstActive ∈ stopTargets "/c/lung" (· == "crew-2") sampleRows ∧
    sampleInstRetired ∉ stopTargets "/c/lung" (· == "crew-2") sampleRows ∧
    stopVerdict sampleRows sampleInstActive.id = .send sampleInstActive.inbox := by
  have hu : underDir "/c/lung" sampleInstActive.journal = true := underDir_below "/c/lung" "j1"
  have hin : sampleInstActive ∈ stopTargets "/c/lung" (· == "crew-2") sampleRows :=
    (mem_stopTargets_iff "/c/lung" (· == "crew-2") sampleRows sampleInstActive).mpr
      ⟨by simp [sampleRows], rfl, hu⟩
  refine ⟨by decide, hu, hin, ?_, ?_⟩
  · simp [stopTargets, sampleRows, sampleInstActive, sampleInstRetired]
  · exact stopTargets_reachable "/c/lung" (· == "crew-2") sampleRows (by decide) sampleInstActive hin

#guard sampleInstActive ∈ stopTargets "/c/lung" (· == "crew-2") sampleRows
#guard stopVerdict sampleRows sampleInstActive.id == .send sampleInstActive.inbox

end LungSpec.Off
