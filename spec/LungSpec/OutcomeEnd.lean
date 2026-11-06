import LungSpec.Outcome
import LungSpec.Reply
import LungSpec.Verifier
import LungSpec.HostDrive
/-! # How the machine ends a run in an outcome (docs/decisions/0020-typed-outcomes.md)

`LungSpec.Outcome` is what a run's end *says*; this module is the machine's side of it, three facts about the step functions the profile's finish tool (`Profile.finishTool ≠ 0`) adds:

* **The final call keeps its tools** (`final_reply_runs_tools`): under the contract a reply to the final call that makes calls is a tool turn, held and run like any other (the machine's own `toolTurn`; the request
  offers the tools, `Reply.final_keeps_tools`, and the reply's calls count, `Reply.admitCallsK_final`). The model can make its last edit and call `finish` in one reply.
* **A finish that ran ends the run** (`settleEnd_done`): once every call of the reply is answered and the first `finish` succeeded, the reply is applied as the run's end, and the agent is done, addressing
  its commissioner with it, whatever else the reply called: no further model call. The refused or failed finish (`bad arguments`, an unknown cited call) does not end it (`endsRun_failed_finish`).
* **Every terminating step sends one report** (`terminal_step_report`): a step that takes the agent to `done` or `failed` sends exactly one payload, and every payload has an outcome that is well formed and
  recorded once (`Outcome.ofReport_ok`, `Outcome.finalize_once`): there is no way for a run to end with none.

What is **not** proved: that the handler's `report` action performs `finalize` with the reply's stored text (`Interp.drive`); the gate is asked on the finish like on a text end, by the handler (`Lung.Interp.runGate`). -/
namespace LungSpec.System
open LungSpec

/-- **The last call keeps the edit tool.** With a finish tool in the profile, a reply with calls to the final request is a tool turn. -/
theorem final_reply_runs_tools (p : Profile) (t : Turn) (calls : List ToolCall) (hk : p.finishTool ≠ 0) (hp : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = false)
    (hh : t.agent.req.handoff = false) (hne : calls ≠ []) (hn : t.held = none) : toolTurn p t calls = true := by
  simp [toolTurn, hk, hp, hc, hh, hn, hne]

/-- A finish that failed (not `ok`) does not end the run. -/
theorem endsRun_failed_finish (p : Profile) (t : Turn) (c : ToolCall) (hc : (t.batch.find? fun c => c.tool == p.finishTool) = some c)
    (h : ∀ g ∈ t.got, g.1.callId = c.id → g.1.outcome.isOk = false) : Turn.endsRun p t = false := by
  simp only [Turn.endsRun, hc, Bool.and_eq_false_imp, List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
  intro _ g hg ⟨h1, h2⟩
  simp [h g hg h1] at h2

/-- **A finish that ran ends the run.** The reply is applied with nothing buffered: the agent is done and addresses its commissioner with it (no further model call), when no steer or follow-up waits. -/
theorem settleEnd_done (t : Turn) (x : Payload) (u : Nat) (hh : t.held = some (x, u)) (hp : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = false)
    (hnh : t.agent.req.handoff = false) (hs : t.agent.pending = []) (hf : t.agent.follow.len = 0) :
    (Turn.settleEnd t).1.agent.phase = .done ∧ (Turn.settleEnd t).2 = [SEffect.send t.agent.parent x] := by
  simp [Turn.settleEnd, Turn.settleGate, hh, agentStepH, agentStep, hp, hc, hnh, Agent.wouldStop, hs, hf, liftEff]

/-- **Every terminating step sends exactly one report to the commissioner.** -/
theorem terminal_step_report (continues : Payload → Bool) (s : Agent) (ev : Event) (hnt : s.phase = .awaitLlm)
    (hT : (agentStep continues s ev).1.phase = .done ∨ (agentStep continues s ev).1.phase = .failed) :
    ∃ to q, (agentStep continues s ev).2 = [Effect.send to q] := by
  revert hT
  cases ev with
  | deliver e =>
    simp only [agentStep, hnt]
    repeat' split
    all_goals intro hT
    all_goals first | (simp_all; done) | skip
  | cancel => simp [agentStep, hnt]
  | sys se =>
    cases se with
    | refused _ _ _ => simp [agentStep, hnt]
    | llmReply x u =>
      simp only [agentStep, hnt]
      repeat' split
      all_goals intro hT
      all_goals first | (simp_all [Agent.issue, Agent.failWith]; done) | skip
    | llmFailed f =>
      simp only [agentStep, hnt]
      repeat' split
      all_goals intro hT
      all_goals first | (simp_all [Agent.failWith]; done) | skip

/-- **Every terminating run has an outcome.** A step that ends the agent sends one report, and whatever it is, its outcome is well formed and is recorded (the first end: `finalize none`). -/
theorem terminal_step_outcome (continues : Payload → Bool) (s : Agent) (ev : Event) (hnt : s.phase = .awaitLlm)
    (hT : (agentStep continues s ev).1.phase = .done ∨ (agentStep continues s ev).1.phase = .failed) :
    ∃ to q, (agentStep continues s ev).2 = [Effect.send to q] ∧ ∀ store final,
      (Outcome.ofReport store final q).ok = true ∧ (Outcome.finalize none (Outcome.ofReport store final q)).isSome = true := by
  obtain ⟨to, q, h⟩ := terminal_step_report continues s ev hnt hT
  exact ⟨to, q, h, fun store final => ⟨Outcome.ofReport_ok store final q, rfl⟩⟩

/-- **A run ended with this outcome** (the first-write stop): its record and its words, once. -/
def endOutcome (o : Outcome.Outcome) (cur : Option String) : Option (Option Entry × String) :=
  (Outcome.finalize cur o).map fun r => (some r.1, r.2)

/-- **What the `report` action does** (the run's end): under the contract the one typed outcome (its record and its words, once); without it the reply's own words as always (`HostDrive.firstReport`). `none`: the run already reported, nothing is written. -/
def endReport (on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) : Option (Option Entry × String) :=
  if on = true then endOutcome (Outcome.ofReport store final p) cur
  else match cur with
    | some _ => none
    | none => some (none, HostDrive.reportText store p)

/-- Off, the report is exactly what it was (`HostDrive.firstReport`) and no record is written. -/
theorem endReport_off (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    ((endReport false store final p cur).elim cur fun r => some r.2) = HostDrive.firstReport store p cur ∧ ∀ r ∈ endReport false store final p cur, r.1 = none := by
  cases cur <;> simp [endReport, HostDrive.firstReport]

/-- On, the end is recorded and reported once: the first time with the outcome's record and its words, never again. -/
theorem endReport_on_once (store : Array String) (final : Bool) (p : Payload) (r : String) :
    endReport true store final p (some r) = none ∧
    endReport true store final p none = some (some (Outcome.record (Outcome.ofReport store final p)), Outcome.render (Outcome.ofReport store final p)) := ⟨rfl, rfl⟩

theorem endOutcome_once (o : Outcome.Outcome) (r : String) : endOutcome o (some r) = none ∧ endOutcome o none = some (some (Outcome.record o), Outcome.render o) := ⟨rfl, rfl⟩

end LungSpec.System
