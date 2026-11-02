import LungSpec.Actor
/-! # Tool runtime, first cut (docs/plan.md S4)

A tool call always gets exactly one result, whatever happens: unknown tool, bad arguments, denied by
policy, or a tool that failed. The pipeline is total (`dispatch`), capabilities are a last-match-wins
ruleset with deny as the default (so an unattended agent can do nothing it was not granted), and a
call from a reply cut off by the length limit is never executed. Locked specification.
-/
namespace LungSpec

abbrev ToolName := Nat

structure ToolCall where
  id   : Nat
  tool : ToolName
  args : Nat          -- handle of the (out-of-line) argument payload
  deriving DecidableEq

inductive ToolOutcome where
  | ok (size : Nat)
  | unknownTool
  | badArgs
  | denied
  | failed
  deriving DecidableEq

structure ToolResult where
  callId  : Nat
  outcome : ToolOutcome

/-- What the registry knows: which tools exist and whether the arguments validate. -/
structure Registry where
  known : ToolName → Bool
  valid : ToolName → Nat → Bool

inductive Verdict | allow | deny
  deriving DecidableEq

/-- Last matching rule wins; no match is a deny. -/
def verdict (rules : List (ToolName → Option Verdict)) (t : ToolName) : Verdict :=
  match rules.reverse.findSome? (fun r => r t) with
  | some v => v
  | none => .deny

/-- The total pipeline. `run` is the actual tool, which may succeed or fail. -/
def dispatch (reg : Registry) (rules : List (ToolName → Option Verdict))
    (run : ToolCall → Option Nat) (c : ToolCall) : ToolResult :=
  if reg.known c.tool = false then ⟨c.id, .unknownTool⟩
  else if reg.valid c.tool c.args = false then ⟨c.id, .badArgs⟩
  else if verdict rules c.tool = .deny then ⟨c.id, .denied⟩
  else match run c with
    | some n => ⟨c.id, .ok n⟩
    | none => ⟨c.id, .failed⟩

/-- A reply cut off by the length limit has unreliable calls: none of them run; each gets `badArgs`. -/
def dispatchAll (reg : Registry) (rules : List (ToolName → Option Verdict))
    (run : ToolCall → Option Nat) (truncated : Bool) (cs : List ToolCall) : List ToolResult :=
  cs.map fun c => if truncated then ⟨c.id, .badArgs⟩ else dispatch reg rules run c

theorem dispatch_id (reg rules run) (c : ToolCall) : (dispatch reg rules run c).callId = c.id := by
  unfold dispatch
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- **Pairing.** Exactly one result per call, in order, for every call. -/
theorem dispatchAll_paired (reg rules run truncated) (cs : List ToolCall) :
    (dispatchAll reg rules run truncated cs).map (·.callId) = cs.map (·.id) := by
  simp only [dispatchAll, List.map_map]
  apply List.map_congr_left
  intro c _
  by_cases h : truncated <;> simp [h, dispatch_id]

/-- A truncated reply executes nothing. -/
theorem truncated_runs_nothing (reg rules run) (cs : List ToolCall) :
    ∀ r ∈ dispatchAll reg rules run true cs, r.outcome = .badArgs := by
  intro r hr
  simp only [dispatchAll, List.mem_map] at hr
  obtain ⟨c, _, rfl⟩ := hr
  simp

/-- Nothing runs unless it exists, validates, and was granted. -/
theorem ok_requires_grant (reg rules run c n) (h : (dispatch reg rules run c).outcome = .ok n) :
    reg.known c.tool = true ∧ reg.valid c.tool c.args = true ∧ verdict rules c.tool = .allow := by
  unfold dispatch at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  rename_i h1 h2 h3
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  cases hv : verdict rules c.tool <;> simp_all

/-- Default deny: with no rules nothing runs. -/
theorem no_rules_no_run (reg run c) : ∀ n, (dispatch reg [] run c).outcome ≠ .ok n := by
  intro n h
  have := (ok_requires_grant reg [] run c n h).2.2
  simp [verdict] at this

/-- Last match wins. -/
theorem verdict_last (rules : List (ToolName → Option Verdict)) (r : ToolName → Option Verdict)
    (t : ToolName) (v : Verdict) (h : r t = some v) : verdict (rules ++ [r]) t = v := by
  simp [verdict, h]

end LungSpec
