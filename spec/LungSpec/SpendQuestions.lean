/-! # SpendQuestions: the two questions a checkpoint asks a decision model

**Decision 0032**, part 4: whether a run that is approaching its allowance is doing work worth another allowance is a
**JUDGMENT**, so a decision model's, and code — not a word list, not a shape, not a threshold on text — turns the
answer into the decision (`LungSpec.Spend.resolve`, over `LungSpec.Judge`'s truth table).

This module is **plain DATA**: the two questions as strings and lists, the state they are asked about by key, and
the words the run's events are rendered to. The **wire encoding is another module's job**: nothing here builds JSON,
opens a socket, or names a provider, a model or an endpoint.

`SpendQuestions` is imported by no `impl/` module (unwired), and it holds no code that decides anything: the table
in `LungSpec.Spend` decides what an answer means.
-/
namespace LungSpec
namespace SpendQuestions

/-- **One question as data**: the name the answer is asked for (`noul` is the typed question whose answer is the
probability that a statement is true — decision 0026), and the statement put to the model. The renderer that becomes
a request is another module's job; this is what it reads. -/
structure Question where
  /-- The key this answer is filed under in the typed reply (`progress`, `success`). -/
  key : String
  /-- The typed question kind: `noul`, a calibrated probability that `asks` is true (decision 0026). -/
  kind : String
  /-- The statement the model is asked to judge, as one concrete sentence. -/
  asks : String
  deriving DecidableEq, Repr

/-- **The progress question**: *is the agent doing real work toward the task, rather than repeating itself,
probing aimlessly or being stuck?* This is the question that decides whether a run keeps its allowance
(`LungSpec.Spend` stops the run `noProgress` only on a confidently low answer). -/
def makingProgress : Question where
  key := "progress"
  kind := "noul"
  asks := "Is the agent doing real work toward the task, rather than repeating itself, probing aimlessly or being stuck?"

/-- **The success question**: *given what it has done so far, is the agent likely to complete the task?* A run whose
history is not converging is not worth another allowance even if each step looks like work. -/
def likelyToSucceed : Question where
  key := "success"
  kind := "noul"
  asks := "Given what the agent has done so far, is the agent likely to complete the task?"

/-- **Both questions, in the order they are asked**: progress first (the design's own question), success second.
Every checkpoint asks both: `LungSpec.Spend.resolve` takes exactly this pair. -/
def questions : List Question := [makingProgress, likelyToSucceed]

/-- **A state key**: the name a value is filed under in the state handed to the model, and what it is. The key is
data, not a parse: the model READS the state, no code ever parses it back. -/
structure StateKey where
  /-- The key in the state's object. -/
  name : String
  /-- What the value is, in words for a reader of this module (never shown to the model as the key's meaning: the
  model reads the value itself). -/
  says : String
  deriving DecidableEq, Repr

/-- **`task`**: the item's **INTENT only** — the request as it was given, never the agent's own report of what it
did, so the judge is not asked to agree with the run's account of itself. -/
def taskKey : StateKey where
  name := "task"
  says := "the item's intent only: the request as given, not the agent's report of what it did"

/-- **`spent`**: what the run has spent so far, **as dollars** — a number the model can read and reason about
(`0.0031` for 3.1 thousandths of a dollar), never a cost-unit score. -/
def spentKey : StateKey where
  name := "spent"
  says := "what the run has spent so far, in dollars, as a decimal the model reads"

/-- **`allowance`**: the allowance the run is being judged against, **as dollars**, so the model can see how far past
it the run is. -/
def allowanceKey : StateKey where
  name := "allowance"
  says := "the allowance one more extension would grant, in dollars, as a decimal the model reads"

/-- **`recent`**: the last events of the run, **as text for the model to READ** — the tools it called and what came
back, the files it changed, in order. **No code ever parses this**: it is not a field, not a score, and nothing in
the harness branches on it (AGENTS.md: a decision never comes from reading prose; this is what the judge reads, and
the judge is the model). -/
def recentKey : StateKey where
  name := "recent"
  says := "the last events of the run as text for the model to read: no code ever parses it"

/-- **The four keys a checkpoint's state carries**, in the order this module lists them: `task`, `spent`,
`allowance`, `recent`. This is the list the request builder reads; nothing here builds or checks the state itself. -/
def stateKeys : List StateKey := [taskKey, spentKey, allowanceKey, recentKey]

theorem makingProgress_key : makingProgress.key = "progress" := rfl

theorem likelyToSucceed_key : likelyToSucceed.key = "success" := rfl

/-- **The list is those two, in this order**: `progress` first, `success` second. It is data for the request
builder; nothing here enforces that a caller sends both (the wire is another module's job). -/
theorem questions_eq : questions = [makingProgress, likelyToSucceed] := rfl

/-- **The two questions have distinct keys**: the names an answer is filed under differ, so a reply keyed by one
cannot be the other. (That a reply is matched to its question is the wire's concern.) -/
theorem questions_keys_distinct : makingProgress.key ≠ likelyToSucceed.key := by decide

/-- **The state's four keys are distinct**: no two of them name the same value. -/
theorem stateKeys_distinct : (stateKeys.map (·.name)).Nodup := by decide

/-- **The kinds are `noul` and `noul`**: the kind each `Question` carries beside its statement, as the list the
request builder reads. (That such an answer bands through `LungSpec.Judge.Thresholds.tri` is `LungSpec.Judge`'s
theorem, not this one's.) -/
theorem questions_kind : questions.map (·.kind) = ["noul", "noul"] := rfl

end SpendQuestions
end LungSpec
