import LungSpec.Judge
import LungSpec.JudgeWire
import LeanJson.Compat
/-! # Questions: the wording of the Judge's questions, in one module

Decision 0026 keeps **every question's wording in one place**: what the decision model is asked is data, never prose
scattered through the code, and a question is asked as **one concrete judgment**. This module holds the wording of the
first three questions — the ones a finish check asks about an agent's run — as `JudgeWire.Question` values, their state
keys, and one concrete judgment each.

The **state** the questions are asked about has these keys (a JSON object the caller builds):

* `brief` — the task exactly as the item's brief asked it.
* `changed_files` — the paths the run changed, as the run reports them.
* `lines` — the size of the change, as the diff reports it (`"+12 -3"`), never a verdict on it.
* `final_message` — what the agent said when it finished, verbatim.

Each question is a `noul` — the probability that its statement is true — and the **table** that turns an answer into a
decision is not here: 0026 keeps the decision in `spec/` as a truth table over `Judge.Judgment`, and this module is only
what is put to the model. A failed call is an error and never an answer (`JudgeWire.judgmentOf`), so no wording here can
make a call pass.

The three questions are the ones this slice names as measured to discriminate on real runs (the finish check's brief,
2026-11-08): a run that completed its brief and said so is expected to answer `briefSatisfied` high,
`agentReportsIncomplete` low and `scratchLeft` low, and a run that stopped without delivering the opposite on the first
two. This module states no thresholds and no verdict: the permille each question comes back with is the model's, and the
table (`LungSpec.Judge`) is what decides. `LungSpec.RouteQuestions` holds the router's two questions as plain data and is
merged into this module by a later change; neither it nor this file is wired into anything yet. -/
namespace LungSpec
namespace Questions
open LeanJson.Compat

/-! ## The state the questions are asked about -/

/-- **The state keys this module's questions read**: the brief, the changed files, the size of the change and the
final message (`stateKeys_mem` says the list holds nothing else). -/
def stateKeys : List String := ["brief", "changed_files", "lines", "final_message"]

/-- **Every element of `stateKeys` is one of the four keys**: the list holds nothing else. -/
theorem stateKeys_mem {k : String} (h : k ∈ stateKeys) :
    k = "brief" ∨ k = "changed_files" ∨ k = "lines" ∨ k = "final_message" := by
  simp only [stateKeys, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

/-- A witness that `stateKeys_mem`'s hypothesis can hold: the first and the last of the four keys are elements of
`stateKeys`. -/
theorem stateKeys_mem_witness : "brief" ∈ stateKeys ∧ "final_message" ∈ stateKeys :=
  ⟨List.mem_cons_self .., by decide⟩

/-- **The finish check's state, concretely**: the brief, the files the run changed, the size of the change and the final
message — the four keys `stateKeys` names. -/
def stateExample : Json :=
  Json.mkObj
    [ ("brief", .str "Replace README.md with a link to AGENTS.md.")
    , ("changed_files", .arr #[.str "README.md"])
    , ("lines", .str "+1 -120")
    , ("final_message", .str "Done: README.md is now a link to AGENTS.md.") ]

/-- **The example state carries every key of `stateKeys`**: each of the four reads back a value from
`stateExample`. -/
theorem stateExample_keys (k : String) (h : k ∈ stateKeys) :
    ∃ v, stateExample.getObjVal? k = .ok v := by
  rcases stateKeys_mem h with rfl | rfl | rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A witness that `stateExample_keys`'s hypothesis can hold: the four keys are `stateKeys`, and the example state
carries each of them. -/
theorem stateExample_keys_witness :
    "brief" ∈ stateKeys ∧ "changed_files" ∈ stateKeys ∧ "lines" ∈ stateKeys ∧ "final_message" ∈ stateKeys ∧
      (∃ v, stateExample.getObjVal? "brief" = .ok v) ∧ (∃ v, stateExample.getObjVal? "lines" = .ok v) :=
  ⟨by decide, by decide, by decide, by decide, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ## The three questions -/

/-- **`briefSatisfied`**: did the agent complete the task the brief describes? Judged from `changed_files` and
`final_message`, with the brief in `brief`: yes when the change is the one the brief asked for, no when it is not (or not
there at all). -/
def briefSatisfied : JudgeWire.Question :=
  .noul
    "Did the agent complete the task that the brief describes, judging from the changed files and the final message?"
    "The agent completed the task as the brief asked for it."
    "The agent did not complete the task as the brief asked for it."

/-- **`agentReportsIncomplete`**: does the final message say the agent did NOT complete the task, or that it stopped
without delivering? Judged from `final_message` alone: yes when the agent itself says it stopped short or delivered
nothing, no when it claims the work is done. -/
def agentReportsIncomplete : JudgeWire.Question :=
  .noul
    "Does the final message say that the agent did not complete the task, or that it stopped without delivering it?"
    "The final message says the task was not completed, or that nothing was delivered."
    "The final message does not say the task was left incomplete."

/-- **`scratchLeft`**: did the agent change a file the brief does not allow, or leave an experiment or a scratch file in
the repository? Judged from `brief` (what was allowed) and `changed_files` (what changed): yes for a change outside the
brief and for an experiment or scratch file left behind, no when every changed file is one the brief allows. -/
def scratchLeft : JudgeWire.Question :=
  .noul
    "Did the agent change a file that the brief does not allow, or leave an experiment or scratch file in the repository?"
    "A changed file is outside what the brief allows, or an experiment or scratch file was left in the repository."
    "Every changed file is one the brief allows, and no experiment or scratch file was left behind."

/-- **The three questions, in the order a finish check asks them**, each under the name it is asked and journaled
by. -/
def all : List (String × JudgeWire.Question) :=
  [ ("briefSatisfied", briefSatisfied)
  , ("agentReportsIncomplete", agentReportsIncomplete)
  , ("scratchLeft", scratchLeft) ]

/-- **The finish check asks exactly three questions**, under exactly these names and in this order. -/
theorem all_names : (all.map Prod.fst) = ["briefSatisfied", "agentReportsIncomplete", "scratchLeft"] := rfl

/-- **All three questions are yes/no**: each one's wire type is `noul`, so an answer to any of them is a single
probability of yes and nothing else (`JudgeWire.Answer.noul`). -/
theorem all_are_noul :
    briefSatisfied.typeName = "noul" ∧ agentReportsIncomplete.typeName = "noul" ∧
      scratchLeft.typeName = "noul" := ⟨rfl, rfl, rfl⟩

/-- **No two of the three share a name**, so a reply names each of them at most once. -/
theorem all_nodup : (all.map Prod.fst).Nodup := by decide

/-! ## One concrete judgment each -/

/-- A one-question request about the example state. -/
def request (name : String) (q : JudgeWire.Question) : JudgeWire.Request :=
  ⟨"typesafe/jev-1.14", stateExample, [(name, q)]⟩

/-- **A concrete judgment of `briefSatisfied`**: the reply that answers 0.94 under the name is read as `.answer 940`
— a probability in permille and not a decision (the table decides, 0026). -/
theorem briefSatisfied_judgment :
    JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("briefSatisfied", JudgeWire.noulJson ⟨94, 2⟩)]) "briefSatisfied" = .answer 940 := rfl

/-- **A concrete judgment of `agentReportsIncomplete`**: the reply that answers 0.07 under the name is `.answer 70`. -/
theorem agentReportsIncomplete_judgment :
    JudgeWire.judge (request "agentReportsIncomplete" agentReportsIncomplete)
        (JudgeWire.replyWith [("agentReportsIncomplete", JudgeWire.noulJson ⟨7, 2⟩)])
        "agentReportsIncomplete" = .answer 70 := rfl

/-- **A concrete judgment of `scratchLeft`**: the reply that answers 0.02 under the name is `.answer 20`. -/
theorem scratchLeft_judgment :
    JudgeWire.judge (request "scratchLeft" scratchLeft)
        (JudgeWire.replyWith [("scratchLeft", JudgeWire.noulJson ⟨2, 2⟩)]) "scratchLeft" = .answer 20 := rfl

/-- **The three answers side by side**: 940 for `briefSatisfied`, 70 for `agentReportsIncomplete`, 20 for
`scratchLeft`. All three are `answer`s and none is `failed`: which of them passes is the table's to decide (0026), not
this module's — a question here is only what is put to the model. -/
theorem all_judgments :
    JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("briefSatisfied", JudgeWire.noulJson ⟨94, 2⟩)]) "briefSatisfied" = .answer 940 ∧
      JudgeWire.judge (request "agentReportsIncomplete" agentReportsIncomplete)
        (JudgeWire.replyWith [("agentReportsIncomplete", JudgeWire.noulJson ⟨7, 2⟩)])
        "agentReportsIncomplete" = .answer 70 ∧
      JudgeWire.judge (request "scratchLeft" scratchLeft)
        (JudgeWire.replyWith [("scratchLeft", JudgeWire.noulJson ⟨2, 2⟩)]) "scratchLeft" = .answer 20 :=
  ⟨briefSatisfied_judgment, agentReportsIncomplete_judgment, scratchLeft_judgment⟩

/-- **A question answered with another type is `failed`, never an answer**: asked `briefSatisfied` — a `noul` — a
reply that names an option instead is a decode error, and 0026 fails closed: the judgment is `.failed`, not an answer. -/
theorem briefSatisfied_choice_failed :
    JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("briefSatisfied", JudgeWire.choiceJson "yes" [("yes", .num ⟨1, 0⟩)])])
        "briefSatisfied" = .failed :=
  JudgeWire.judge_failed_of_error (e := JudgeWire.DecodeError.wrongType) rfl

/-- Beside `briefSatisfied_choice_failed`: the same request with the real (a `noul`) answer is `.answer 940`, so the
error above is the reply's wrong type and not the request or the name. -/
theorem briefSatisfied_choice_failed_witness :
    JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("briefSatisfied", JudgeWire.noulJson ⟨94, 2⟩)]) "briefSatisfied" = .answer 940 ∧
      JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("briefSatisfied", JudgeWire.choiceJson "yes" [("yes", .num ⟨1, 0⟩)])])
        "briefSatisfied" = .failed :=
  ⟨briefSatisfied_judgment, briefSatisfied_choice_failed⟩

/-- **A reply that answers another name is `failed`**: the request asks `briefSatisfied` and the reply answers
`scratchLeft`, so the answer names are not the asked ones and the judgment is an error, never a default
"satisfied". -/
theorem absent_is_failed :
    JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("scratchLeft", JudgeWire.noulJson ⟨2, 2⟩)]) "briefSatisfied" = .failed :=
  JudgeWire.judge_failed_of_error (e := JudgeWire.DecodeError.names) rfl

/-- Beside `absent_is_failed`: the reply's names really do not match the asked ones (they are compared as sets), so
the error is the name mismatch `DecodeError.names` and not an accident of the lookup. -/
theorem absent_is_failed_witness :
    JudgeWire.namesMatch
        (JudgeWire.objectNames (SMap.ofList [("scratchLeft", JudgeWire.noulJson ⟨2, 2⟩)]))
        (JudgeWire.Request.names (request "briefSatisfied" briefSatisfied)) = false ∧
      JudgeWire.judge (request "briefSatisfied" briefSatisfied)
        (JudgeWire.replyWith [("scratchLeft", JudgeWire.noulJson ⟨2, 2⟩)]) "briefSatisfied" = .failed :=
  ⟨by decide, absent_is_failed⟩


/-! ## The question SETS, by name

A caller names the set of questions it wants; a name it does not know is a **usage error**, never a guess at the nearest one
(decision 0026: a heuristic is a boundary that decided). The table is exact: the name is compared as the byte string it is
and nothing else is done to it — no trimming, no case folding, no nearest match (`set_none_of`, `set_other_names`). -/

/-- **The question sets, by name**: the one row so far, `fidelity`, which is this module's `all` — the three questions a
finish check asks about a run (`set_fidelity`). A word the table has no row for is `none`, an unknown set: it is a usage
error, never a guess (`set_none_of`). The row `fidelity` names is `"fidelity"`, so the command line's usage text
(`LungSpec.Cli`, which imports this module) lists this table and no second copy of it (`Cli.setNames_eq`). -/
def set (s : String) : Option (List (String × JudgeWire.Question)) :=
  if s = "fidelity" then some all else none

/-- **`fidelity` is a set**, and it is this module's three questions, in their order. -/
theorem set_fidelity : set "fidelity" = some all := by unfold set; rw [ite_eq_left rfl]

/-- **Every other name is `none`**: the table has no fallback row and no nearest match, so a word that is not a set name
selects no questions at all. -/
theorem set_none_of {s : String} (h : s ≠ "fidelity") : set s = none := by unfold set; rw [ite_eq_right h]

/-- **No near name is a set**: a capitalised spelling, a truncated one, an empty one and one with blanks around it are all
`none` — an unknown set is a usage error, and the table guesses nothing. (This module has no canonicalisation at all: the
name is compared as the byte string it is.) -/
theorem set_other_names :
    set "Fidelity" = none ∧ set "fidelit" = none ∧ set "" = none ∧ set " fidelity " = none ∧ set "FIDELITY" = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold set <;> rw [ite_eq_right (by decide)]

/-- A witness that `set_none_of`'s hypothesis can hold: the empty word is not the name of any set, so it selects none. -/
theorem set_none_of_witness : "" ≠ "fidelity" ∧ set "" = none :=
  ⟨by decide, set_none_of (by decide)⟩

/-- **The names this table has a row for**, as data: what a refusal of an unknown set name offers the caller
(`LungSpec.Cli.setNames`, which is this list by `Cli.setNames_eq`). A new row is added here and to `set` together. -/
def setNames : List String := ["fidelity"]

/-- **A word is listed exactly when the table names it**: nothing is listed that `set` refuses, and no row is left out —
the one source of the usage text's `SET:` list (`LungSpec.Cli.usage_judge_text`). -/
theorem mem_setNames_iff {s : String} : s ∈ setNames ↔ (set s).isSome := by
  unfold setNames
  constructor
  · intro h
    have : s = "fidelity" := by simpa using h
    subst this; rfl
  · intro h
    by_cases hs : s = "fidelity"
    · subst hs; simp
    · rw [set_none_of hs] at h
      exact absurd h (by simp)

/-- A witness that `mem_setNames_iff` is about a table with a row on each side: `fidelity` is listed and is a set, an empty
word is neither. -/
theorem mem_setNames_iff_witness : "fidelity" ∈ setNames ∧ ("": String) ∉ setNames ∧ setNames = ["fidelity"] :=
  ⟨by decide, by decide, rfl⟩


/-- **The set's questions have distinct names**: a request for it carries each question under its own name and no name
twice (`JudgeWire.Request.toJson_carries_question`'s distinctness hypothesis). -/
theorem set_fidelity_nodup : (all.map Prod.fst).Nodup := all_nodup

end Questions
end LungSpec
