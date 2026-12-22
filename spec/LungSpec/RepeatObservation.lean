module
public import VbmLlm.OpenAI.Request

/-! `Turn.lean` §isRepeated compares handles before dispatch. The worker incident
(calls 336–413, task lung-in-a-fresh-scripts-wt-worktree-50a8b6) had fresh
handles and identical displayed results. This is instead a post-execution
wire projection, after image expansion. Equal observations do not imply equal
effects, success, read-only execution, or lack of progress. Never skip a call.
The first result stays in this request; the journal is not rewritten. -/
namespace LungSpec.RepeatObservation
open VbmLlm.OpenAI
@[expose] public section

structure Observation where
  name : String
  args : String
  output : String
  deriving DecidableEq

structure State where
  previous : Option Observation := none
  pending : Option ToolCall := none

def reference := "[Same tool, arguments and displayed output as the preceding call. See the first result in this run of identical calls. Effects may differ.]"

def display (prev : Option Observation) (now : Observation) : String :=
  if prev = some now ∧ reference.utf8ByteSize < now.output.utf8ByteSize then reference else now.output

/-- Different tool, arguments or displayed output cannot be collapsed. -/
theorem changed_only_for_duplicate (prev : Option Observation) (now : Observation)
    (h : display prev now ≠ now.output) : prev = some now ∧ reference.utf8ByteSize < now.output.utf8ByteSize := by
  unfold display at h
  split at h
  · assumption
  · contradiction

private def sample : Observation := ⟨"python", "{}", reference ++ "!"⟩
example : display (some sample) sample ≠ sample.output := by decide +kernel
example : display none sample = sample.output := by simp [display]

/-- Only consecutive, correctly paired singleton exchanges qualify. Any other
message breaks adjacency. Carry original output, never the reference text. -/
def step (s : State) (m : RequestMessage) : RequestMessage × State :=
  match m with
  | .assistant _ [c] => (m, { previous := if s.pending.isSome then none else s.previous, pending := some c })
  | .tool id text =>
    match s.pending with
    | some c =>
      if id = c.id then
        let now : Observation := ⟨c.name, c.arguments, text⟩
        (.tool id (display s.previous now), { previous := some now })
      else (m, {})
    | none => (m, {})
  | _ => (m, {})

def project (s : State) : List RequestMessage → List RequestMessage
  | [] => []
  | m :: ms => let (out, next) := step s m; out :: project next ms

@[simp] theorem length_project (s : State) (ms : List RequestMessage) :
    (project s ms).length = ms.length := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp [project, ih]

/-- Appending more observations cannot rewrite the existing prefix. -/
theorem project_prefix (s : State) (xs ys : List RequestMessage) :
    (project s (xs ++ ys)).take xs.length = project s xs := by
  induction xs generalizing s with
  | nil => simp [project]
  | cons m ms ih => simp [project, ih]

private def ask (id : String) : RequestMessage := .assistant none [⟨id, sample.name, sample.args⟩]
example : project {} [ask "a", .tool "a" sample.output, ask "b", .tool "b" sample.output] =
    [ask "a", .tool "a" sample.output, ask "b", .tool "b" reference] := by decide +kernel
end
end LungSpec.RepeatObservation
