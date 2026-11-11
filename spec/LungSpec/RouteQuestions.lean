import Init
/-! # The router's questions, as data

The two questions a host asks its decision model about an item once it has claimed it, so that `LungSpec.Route` can turn the
answers into a model class and a reasoning level. **This file is data only**: strings and lists, no logic, no wire encoding
(the encoding is another module's job) and no model or provider name. It is merged into `Questions.lean` once that module
exists (decision 0026 keeps every question's wording in one place).

Two questions, never more (`all`):

* `reasoning` — a `score` question over the four ordered criteria of `LungSpec.Route.Level` (`none < low < normal < high`).
* `class` — a `choice` question over the three ordered classes of `LungSpec.Route.Class` (`fast < everyday < frontier`).

**The ORDER is the contract.** Position `i` of a question's `options` is the option at rank `i` of its ladder, which is the
order `Class.all`/`Level.all` and `argmaxUp` read a `LungSpec.Route.Answers` probability list in. A question whose options
were reordered would silently mean something else, so the order is written once here and never permuted.

**The state is `task`** (`stateKey`): the item's INTENT ONLY — what the queue and the inbox carry as the brief. It must never
hold the harness's own instructions, the worker brief's rules, or the text of this specification: measured on 2026-11-10, the
harness's own prose inflates the score, so a task buried in instructions is scored above the work it asks for.

**There is deliberately no "costly" question.** Measured on the same day: asked whether a task is costly, the decision model
said yes to nearly everything, and the question discriminated nothing. A question that cannot separate its options is noise
in the table, not information for it.

Wired (2026-11-11): `LungSpec.RouteRun.questions` is the wire form of these two questions (`reasoning` as a `score` over the
levels' labels, `class` as a `choice` over the classes' keys, in the order above), `LungSpec.RouteRun.stateOf` is the state
they are asked about (the item's intent, cut where `pool/enqueue`'s own clause begins), and `lung-agent route` asks them
(decisions 0030/0034; `pool/claim` behind its `route` key). Out of scope: how the answers reach `LungSpec.Route`, the `Judge`
client's transport, and escalating a retry. -/
namespace LungSpec
namespace RouteQuestions

/-- What kind of answer a question takes: a `score` over ordered criteria, or a `choice` between named options. The two kinds the
Judge port answers with probabilities (decision 0026). -/
inductive Kind where
  /-- One graded answer over ordered criteria: every criterion gets a probability. -/
  | score
  /-- One alternative out of several: every option gets a probability. -/
  | choice
  deriving Repr, DecidableEq

/-- **One option of a question**: the value an answer names (the label the ladder uses) and the criterion put to the model. The
wording is asked of the model and is never parsed by code: the answer is a probability, not a reading of the prose. -/
structure Option where
  /-- The value, spelled exactly as the ladder spells it. -/
  value : String
  /-- The criterion, in one sentence, as the model reads it. -/
  text : String
  deriving Repr, DecidableEq

/-- **A question**: the key it is journaled under, its kind, the state it is asked about, and its options in order. -/
structure Question where
  /-- The question's key in the journal and on the wire. -/
  key : String
  /-- `score` over ordered criteria, or `choice` between options. -/
  kind : Kind
  /-- The state key the question is asked about (`stateKey`). -/
  state : String
  /-- The question itself, in one sentence: one concrete judgment per question. -/
  prompt : String
  /-- The options, in the order of their ladder: position `i` is rank `i`. -/
  options : List Option
  deriving Repr, DecidableEq

/-- **The state key**: the item's intent, and nothing of the harness's own (see the note above). -/
def stateKey : String := "task"

/-- **`reasoning`** — a `score` question: how much reasoning the task needs, over the four normalised levels. A mechanical
edit, a lookup or a deleting-something-clearly-named is `none`; a routine change that follows an obvious pattern is `low`;
care across several parts and some judgement is `normal`; deep multi-step reasoning, a proof, or a design with subtle
invariants where a mistake is easy to make is `high`. -/
def reasoning : Question where
  key := "reasoning"
  kind := .score
  state := stateKey
  prompt := "How much reasoning does this task need, from none to high?"
  options :=
    [ ⟨"none", "A mechanical edit, a lookup, or deleting something clearly named."⟩
    , ⟨"low", "A routine change that follows an obvious pattern."⟩
    , ⟨"normal", "A change that needs care across several parts, and some judgement."⟩
    , ⟨"high",
        "Deep multi-step reasoning, a proof, or a design with subtle invariants where a mistake is easy to make."⟩ ]

/-- **`class`** — a `choice` question: which model class the task needs. `fast` for a small well-specified edit a quick cheap
model can do reliably; `everyday` for ordinary engineering work in a familiar codebase; `frontier` for hard, novel or
high-stakes work where the strongest model is worth its cost. -/
def «class» : Question where
  key := "class"
  kind := .choice
  state := stateKey
  prompt := "Which model class does this task need?"
  options :=
    [ ⟨"fast", "A small, well-specified edit that a quick, cheap model can do reliably."⟩
    , ⟨"everyday", "Ordinary engineering work in a familiar codebase."⟩
    , ⟨"frontier", "Hard, novel or high-stakes work, where the strongest model is worth its cost."⟩ ]

/-- **The routing questions**: the `reasoning` score and the `class` choice, and nothing else. -/
def all : List Question := [reasoning, «class»]

/-- **The router asks exactly two questions**: an item's class and its level, no third question and no "costly" one. -/
theorem all_length : all.length = 2 := rfl

/-- **The `reasoning` question is a score over four criteria**: one per level of the ladder, so an answer to it is well formed
exactly when it carries four probabilities (`LungSpec.Route.Level.all_length`). -/
theorem reasoning_options : reasoning.kind = .score ∧ reasoning.options.length = 4 := ⟨rfl, rfl⟩

/-- **The `class` question is a choice between three classes**: one per class of the ladder, so an answer to it is well formed
exactly when it carries three probabilities (`LungSpec.Route.Class.all_length`). -/
theorem class_options : «class».kind = .choice ∧ «class».options.length = 3 := ⟨rfl, rfl⟩

/-- **Both questions are asked about the item's intent alone**: neither one's state is anything but `task`. -/
theorem state_is_task (q : Question) (h : q ∈ all) : q.state = "task" := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

/-- **The `reasoning` options are their ladder's own spellings, in its order**: `none`, `low`, `normal`, `high` — the order
`LungSpec.Route.Level.all` is in, which is the order a probability list is read in. -/
theorem reasoning_values :
    reasoning.options.map (fun o => o.value) = ["none", "low", "normal", "high"] := rfl

/-- **The `class` options are their ladder's own spellings, in its order**: `fast`, `everyday`, `frontier` — the order
`LungSpec.Route.Class.all` is in, which is the order a probability list is read in. -/
theorem class_values :
    «class».options.map (fun o => o.value) = ["fast", "everyday", "frontier"] := rfl

end RouteQuestions
end LungSpec
