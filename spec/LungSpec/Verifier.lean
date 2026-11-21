import LungSpec.Host
/-! # The finish gate (the verifier) as laws (decision 0007)

The old driver kept this policy in code: when an agent was about to finish, run the checks (a verify command, a required pattern,
"did anything change", "is any work still open"); on a failure send the feedback back as a steer and let the loop go on, a bounded
number of times, then let it finish. Here the *policy* is the machine's and is proved; the *checks* are a handler (the verifier
port), which answers with one verdict.

* A reply that would end the run is **held** and the verifier asked (`gate`), while the profile allows it (`gateRounds`) and has not
  used its refusals up. The agent has not finished.
* A **pass** lets the reply stand: exactly what would have happened without a gate.
* A **refusal** delivers the verifier's feedback to the agent as a steer, applies the reply as a continuing turn (the loop goes on) and
  counts the refusal.
* The verifier can refuse at most `gateRounds` times; after that no gate is asked and the run finishes. -/
namespace LungSpec.System
open LungSpec

/-- **No finish without asking.** A finishing reply on a normal turn, while refusals remain, is held and the verifier asked; the agent
itself is untouched (it has not finished, nothing is added to its context). -/
theorem gate_holds_finish (p : Profile) (t : Turn) (x : Payload) (u : Nat) (trunc : Bool) (hg : gateTurn p t [] = true) :
    turnStep p t (.llmReply x u [] trunc) = ({ t with held := some (x, u), checking := true }, [SEffect.gate x]) := by
  have hn : t.held.isNone = true := by simp only [gateTurn, Bool.and_eq_true] at hg; exact hg.1.2
  have hnone : t.held = none := by simpa using hn
  simp [turnStep, toolTurn, hg, hnone]

/-- **A pass changes nothing.** The reply is applied exactly as it would be with no gate. -/
theorem gate_pass_is_ungated (t : Turn) (fb : Payload) (x : Payload) (u : Nat) (hh : t.held = some (x, u)) :
    (Turn.settleGate t true fb).1.agent = (agentStepH (fun _ => false) t.agent (.sys (.llmReply x u))).1 := by
  simp [Turn.settleGate, hh]

/-- **A refusal is counted.** -/
theorem gate_refusal_counts (t : Turn) (fb : Payload) (x : Payload) (u : Nat) (hh : t.held = some (x, u)) :
    (Turn.settleGate t false fb).1.rounds = t.rounds + 1 := by
  simp [Turn.settleGate, hh]

/-- **A refusal's feedback reaches the agent.** It is buffered, ahead of anything that follows, as a steer from the commissioner, so
the next model call carries it (and the cache stays append-only). -/
theorem gate_refusal_buffers (a : Agent) (hph : a.phase = .awaitLlm) (fb : Payload) (hs : fb.size ≤ a.admitCap) :
    (injectAll a [fb]).pending = a.pending ++ [Block.user a.parent fb] := by
  have := (injectAll_pending [fb] a hph (by simpa using hs)).1
  simpa using this

/-- **The verifier is asked only while it may still refuse.** With no refusals left, a finishing reply asks nobody. -/
theorem gate_stops (p : Profile) (t : Turn) (x : Payload) (u : Nat) (trunc : Bool) (hr : p.gateRounds ≤ t.rounds) :
    ∀ r, SEffect.gate r ∉ (turnStep p t (.llmReply x u [] trunc)).2 := by
  intro r hr'
  have hg : gateTurn p t [] = false := by
    simp [gateTurn, Nat.not_lt.mpr hr]
  simp only [turnStep, toolTurn, hg, List.isEmpty_nil] at hr'
  split at hr'
  · simp at hr'
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.false_and] at hr'
    simp only [delegate, List.mem_map] at hr'
    obtain ⟨y, _, hy⟩ := hr'
    cases y <;> simp [liftEff] at hy

/-! ## The refusal budget is respected in every execution -/

def RoundsOk (p : Profile) (t : Turn) : Prop := t.rounds ≤ p.gateRounds ∧ (t.checking = true → t.rounds < p.gateRounds)

theorem settle_roundsOk (p : Profile) (t : Turn) (h : RoundsOk p t) : RoundsOk p (Turn.settle t).1 := by
  unfold Turn.settle
  split <;> exact h

theorem settleOr_roundsOk (p : Profile) (t : Turn) (h : RoundsOk p t) : RoundsOk p (Turn.settleOr p t).1 := by
  unfold Turn.settleOr
  split
  · unfold Turn.settleEnd Turn.settleGate
    split
    · exact h
    · simp only [ite_true]; exact ⟨h.1, fun hc => by simp at hc⟩
  · exact settle_roundsOk p t h

theorem settleGate_roundsOk (p : Profile) (t : Turn) (pass : Bool) (fb : Payload) (h : RoundsOk p t) (hc : t.checking = true) :
    RoundsOk p (Turn.settleGate t pass fb).1 := by
  unfold Turn.settleGate
  split
  · exact h
  · by_cases hp : pass = true
    · simp only [hp, ite_true]; exact ⟨h.1, fun hc => by simp at hc⟩
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false]
      exact ⟨Nat.succ_le_of_lt (h.2 hc), fun hc => by simp at hc⟩

theorem turnStep_roundsOk (p : Profile) (t : Turn) (h : RoundsOk p t) (e : SEvent) : RoundsOk p (turnStep p t e).1 := by
  cases e with
  | deliver ch env =>
    cases ch
    · simp only [turnStep, delegate]; exact h
    · simp only [turnStep, delegate]; exact h
    · simp only [turnStep]; exact h
  | cancel => simp only [turnStep, delegate]; exact h
  | llmReply x u calls trunc =>
    simp only [turnStep]
    split
    · exact h
    · split
      · split
        · exact settleOr_roundsOk p _ h
        · exact h
      · split
        · rename_i hgt
          simp only [gateTurn, Bool.and_eq_true, decide_eq_true_eq] at hgt
          exact ⟨h.1, fun _ => hgt.2⟩
        · simp only [delegate]; exact h
  | llmFailed f =>
    simp only [turnStep]
    split
    · exact h
    · simp only [delegate]; exact h
  | toolDone r hd n =>
    simp only [turnStep]
    split
    · split
      · exact settleOr_roundsOk p _ h
      · exact h
    · exact h
  | memoryReply _ _ _ => simp only [turnStep]; exact h
  | tick _ => simp only [turnStep]; exact h
  | gateDone pass hd n =>
    simp only [turnStep]
    split
    · rename_i hc
      exact settleGate_roundsOk p _ pass _ h (by simp at hc; exact hc.1)
    · exact h

/-- **The verifier refuses at most `gateRounds` times, in every execution**: after that a finish is never held. -/
theorem turn_rounds_reach (p : Profile) {t : turnCore.State} (h : Reach turnCore p t) : RoundsOk p t := by
  induction h with
  | start => exact ⟨Nat.zero_le _, fun hc => by simp [turnCore] at hc⟩
  | input e _ ih => exact turnStep_roundsOk p _ ih e

end LungSpec.System
