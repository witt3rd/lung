import LeanJson.Compat
import LungSpec.Instances
/-! # Reading the instance index and answering `stop`, as functions (glue F1c: `Lung.Instances`'s deciding code)

`Instances.entries` chose which files of the index directory are entries (by their name), parsed each and kept the ones that say what an entry says; `Instances.stop` matched the
spec's verdict and acted on each arm; `envMs` parsed a number out of the environment. Here the choosing is a function: the handler lists the directory, reads the files `indexFiles` names,
and hands their texts to `readEntries`; it asks `stopPlan` and either reports the refusal's words or writes the request into the inbox it names.

* **Only the index's files are read** (`indexFiles_sub`, `mem_indexFiles`): a file whose name is not an entry's (a `.retired` mark, a lock, anything else) is never opened.
* **An entry is what a file says, or nothing** (`mem_readEntries`, `readEntries_nonjson`): a file that is not JSON, or does not say what an entry says, is skipped, never read as a
  half-entry; none is invented, and the order is the order of the files.
* **A stop is a refusal with its words, or the inbox it goes to** (`stopPlan_ok_iff`, `stopPlan_error_iff`): the same two outcomes as `stopVerdict`, as data the handler needs no spec constructor to read.

What is **not** proved: that the handler reads every file `indexFiles` names and in their order; that a file read is the file's text. `impl/Lung/InstancesReadCheck.lean` pins every function
against the code `Instances.lean` held. -/
namespace LungSpec.InstancesRead
open LeanJson.Compat LungSpec.Instances

/-- The files of the index directory that are entries, by name, in the order listed. -/
def indexFiles (names : List String) : List String := names.filter isIndexFile

theorem indexFiles_sub (names : List String) : ∀ n ∈ indexFiles names, n ∈ names ∧ isIndexFile n = true := by
  intro n h; simpa [indexFiles] using h

theorem mem_indexFiles (names : List String) (n : String) : n ∈ indexFiles names ↔ n ∈ names ∧ isIndexFile n = true := by
  simp [indexFiles]

/-- The entries the files say, in the order of the files: a file that is not JSON, or does not say what an entry says, is skipped. -/
def readEntries (texts : List String) : List Instance :=
  texts.filterMap fun t => ((Json.parse t).toOption).bind Instance.ofJson

theorem mem_readEntries (texts : List String) (i : Instance) :
    i ∈ readEntries texts ↔ ∃ t ∈ texts, ∃ j, Json.parse t = .ok j ∧ Instance.ofJson j = some i := by
  simp only [readEntries, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases hp : Json.parse t with
    | error e => simp [hp, Except.toOption] at h
    | ok j => exact ⟨t, ht, j, hp, by simpa [hp, Except.toOption] using h⟩
  · rintro ⟨t, ht, j, hp, h⟩
    exact ⟨t, ht, by simp [hp, h, Except.toOption]⟩

theorem readEntries_nonjson (t : String) (e : String) (h : Json.parse t = .error e) : readEntries [t] = [] := by
  simp [readEntries, h, Except.toOption]

/-- What `stop` does with an id: the refusal's words, or the inbox to write the request into. -/
def stopPlan (rows : Rows) (id : String) : Except String String :=
  match stopVerdict rows id with
  | .refuse msg => .error msg
  | .send inbox => .ok inbox

theorem stopPlan_ok_iff (rows : Rows) (id ib : String) : stopPlan rows id = .ok ib ↔ stopVerdict rows id = .send ib := by
  unfold stopPlan; cases stopVerdict rows id <;> simp

theorem stopPlan_error_iff (rows : Rows) (id msg : String) : stopPlan rows id = .error msg ↔ stopVerdict rows id = .refuse msg := by
  unfold stopPlan; cases stopVerdict rows id <;> simp

/-- The request reaches an instance exactly when it is listed and running (`stopVerdict_send_iff`), through the plan. -/
theorem stopPlan_ok_running (rows : Rows) (id ib : String) :
    stopPlan rows id = .ok ib ↔ ∃ i, rows.find? (·.1.id == id) = some (i, true) ∧ i.inbox = ib := by
  rw [stopPlan_ok_iff]; exact stopVerdict_send_iff rows id ib

end LungSpec.InstancesRead
