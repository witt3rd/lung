import LungSpec.Records
/-! # What the chief shows when asked to list or read (decision 0007: the listings leave the handler)

`list_asks`, `list_items` and `read_item` change nothing; they tell the model what the ledger and the chief's record hold. Their words and the choice of what to
show (which asks are "in your record", what a held item says, when the held decision is shown) were written inside `Chief.call`. They are here, pure and total.
The handler reads the ledger's open asks and the record, and prints what these return.

* **No ask is hidden and none is invented** (`listAsks_entries`, `listAsks_names_each`): the listing has exactly one entry for each open ask of the ledger, in
  order, each naming its number; an empty ledger says so. The same for the record (`listItems_entries`, `listItems_names_each`).
* **An entry says where its ask stands** (`entry_not_taken`, `entry_stage`): `not taken` when the record has no item for it, the item's stage otherwise.
* **A held item shows its key** (`itemLine_held_key`), and a title is cut at 60 characters in the listing (the full title is `readItem`'s).
* **Reading an item shows everything the chief knows of it**: intent, done when, verdict, the steward's report verbatim (`readItem_intent`, `_done_when`,
  `_verdict`, `_report`), and the held decision exactly when there is one (`readItem_shows_hold`, `readItem_no_hold`).

What is **not** proved: that the record and the ledger are what the world holds. `impl/Lung/ShowCheck.lean` pins every string byte for byte. -/
namespace LungSpec.ChiefShow
open LungSpec LungSpec.Records

/-- An open ask of the ledger, as the chief lists it. -/
structure AskLine where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String

/-- The lines of a listing, joined by newlines (no trailing one). -/
def joinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: t => x ++ "\n" ++ joinLines t

theorem mem_joinLines {s : String} : ∀ {l : List String}, s ∈ l → ∃ a b : String, joinLines l = a ++ s ++ b
  | [], h => by cases h
  | [x], h => by
    simp at h; subst h; exact ⟨"", "", by simp [joinLines]⟩
  | x :: y :: t, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨"", "\n" ++ joinLines (y :: t), by simp [joinLines, String.append_assoc]⟩
    · obtain ⟨a, b, e⟩ := mem_joinLines (l := y :: t) (by simpa using h)
      exact ⟨x ++ "\n" ++ a, b, by simp [joinLines, e, String.append_assoc]⟩

/-- Where an ask stands in the record. -/
def standing (items : List Item) (n : Nat) : String :=
  match items.find? (·.issue == n) with
  | some i => Refusal.stageName i.stage
  | none => "not taken"

def askEntry (items : List Item) (a : AskLine) : String :=
  "#" ++ toString a.issue ++ " [" ++ standing items a.issue ++ "] " ++ a.title ++ "\n   Intent: " ++ a.intent ++ "\n   Done when: " ++ a.doneWhen

/-- The listing of the ledger's open asks. -/
def listAsks (asks : List AskLine) (items : List Item) : String :=
  if asks.isEmpty then "(the ledger has no open asks)" else joinLines (asks.map (askEntry items))

theorem listAsks_entries (asks : List AskLine) (items : List Item) (h : asks ≠ []) :
    listAsks asks items = joinLines (asks.map (askEntry items)) ∧ (asks.map (askEntry items)).length = asks.length := by
  simp [listAsks, h]

theorem listAsks_empty (items : List Item) : listAsks [] items = "(the ledger has no open asks)" := rfl

/-- **Every open ask is listed, naming its number.** -/
theorem listAsks_names_each (asks : List AskLine) (items : List Item) (a : AskLine) (h : a ∈ asks) :
    ∃ x y : String, listAsks asks items = x ++ ("#" ++ toString a.issue) ++ y := by
  have hne : asks.isEmpty = false := by cases asks with | nil => cases h | cons => rfl
  obtain ⟨p, q, e⟩ := mem_joinLines (List.mem_map_of_mem (f := askEntry items) h)
  refine ⟨p ++ "", " [" ++ standing items a.issue ++ "] " ++ a.title ++ "\n   Intent: " ++ a.intent ++ "\n   Done when: " ++ a.doneWhen ++ q, ?_⟩
  simp only [listAsks, hne, Bool.false_eq_true, ite_false, e, askEntry, String.append_assoc, String.append_empty]

theorem entry_not_taken (items : List Item) (a : AskLine) (h : items.find? (·.issue == a.issue) = none) :
    askEntry items a = "#" ++ toString a.issue ++ " [" ++ "not taken" ++ "] " ++ a.title ++ "\n   Intent: " ++ a.intent ++ "\n   Done when: " ++ a.doneWhen := by
  simp only [askEntry, standing, h]

theorem entry_stage (items : List Item) (a : AskLine) (i : Item) (h : items.find? (·.issue == a.issue) = some i) :
    askEntry items a = "#" ++ toString a.issue ++ " [" ++ Refusal.stageName i.stage ++ "] " ++ a.title ++ "\n   Intent: " ++ a.intent ++ "\n   Done when: " ++ a.doneWhen := by
  simp [askEntry, standing, h]

/-! ### The record -/

/-- One line of the record's listing: the ask, its stage, its title cut at 60 characters, and the key of its hold when it is held. -/
def itemLine (i : Item) : String :=
  "#" ++ toString i.issue ++ " " ++ Refusal.stageName i.stage ++ " " ++ (i.title.take 60).toString ++ (if i.stage == .held then "  (held: key " ++ toString i.holdKey ++ ")" else "")

def listItems (items : List Item) : String :=
  if items.isEmpty then "(the record is empty)" else joinLines (items.map itemLine)

theorem listItems_entries (items : List Item) (h : items ≠ []) :
    listItems items = joinLines (items.map itemLine) ∧ (items.map itemLine).length = items.length := by
  simp [listItems, h]

theorem listItems_names_each (items : List Item) (i : Item) (h : i ∈ items) :
    ∃ x y : String, listItems items = x ++ ("#" ++ toString i.issue ++ " " ++ Refusal.stageName i.stage ++ " ") ++ y := by
  have hne : items.isEmpty = false := by cases items with | nil => cases h | cons => rfl
  obtain ⟨p, q, e⟩ := mem_joinLines (List.mem_map_of_mem (f := itemLine) h)
  refine ⟨p, (i.title.take 60).toString ++ (if i.stage == .held then "  (held: key " ++ toString i.holdKey ++ ")" else "") ++ q, ?_⟩
  simp only [listItems, hne, Bool.false_eq_true, ite_false, e, itemLine, String.append_assoc]

theorem itemLine_held_key (i : Item) (h : i.stage = .held) : ∃ a, itemLine i = a ++ "  (held: key " ++ toString i.holdKey ++ ")" := by
  refine ⟨"#" ++ toString i.issue ++ " " ++ Refusal.stageName i.stage ++ " " ++ (i.title.take 60).toString, ?_⟩
  simp [itemLine, h, String.append_assoc]

theorem itemLine_not_held (i : Item) (h : i.stage ≠ .held) : itemLine i = "#" ++ toString i.issue ++ " " ++ Refusal.stageName i.stage ++ " " ++ (i.title.take 60).toString := by
  simp [itemLine, h]

/-- What the chief shows of one item. -/
def readItem (i : Item) : String :=
  "#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: " ++ i.doneWhen ++ "\nverdict: " ++ i.verdict ++
    "\nsteward report:\n" ++ i.report ++ (if i.holdText != "" then "\nheld decision (key " ++ toString i.holdKey ++ "):\n" ++ i.holdText else "")

theorem readItem_intent (i : Item) : ∃ a b : String, readItem i = a ++ i.intent ++ b :=
  ⟨"#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: ",
   "\nDone when: " ++ i.doneWhen ++ "\nverdict: " ++ i.verdict ++ "\nsteward report:\n" ++ i.report ++ (if i.holdText != "" then "\nheld decision (key " ++ toString i.holdKey ++ "):\n" ++ i.holdText else ""),
   by simp [readItem, String.append_assoc]⟩

theorem readItem_done_when (i : Item) : ∃ a b : String, readItem i = a ++ i.doneWhen ++ b :=
  ⟨"#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: ",
   "\nverdict: " ++ i.verdict ++ "\nsteward report:\n" ++ i.report ++ (if i.holdText != "" then "\nheld decision (key " ++ toString i.holdKey ++ "):\n" ++ i.holdText else ""),
   by simp [readItem, String.append_assoc]⟩

theorem readItem_verdict (i : Item) : ∃ a b : String, readItem i = a ++ i.verdict ++ b :=
  ⟨"#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: " ++ i.doneWhen ++ "\nverdict: ",
   "\nsteward report:\n" ++ i.report ++ (if i.holdText != "" then "\nheld decision (key " ++ toString i.holdKey ++ "):\n" ++ i.holdText else ""),
   by simp [readItem, String.append_assoc]⟩

theorem readItem_report (i : Item) : ∃ a b : String, readItem i = a ++ i.report ++ b :=
  ⟨"#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: " ++ i.doneWhen ++ "\nverdict: " ++ i.verdict ++ "\nsteward report:\n",
   (if i.holdText != "" then "\nheld decision (key " ++ toString i.holdKey ++ "):\n" ++ i.holdText else ""),
   by simp [readItem, String.append_assoc]⟩

/-- **A held decision is shown exactly when there is one**, with its key. -/
theorem readItem_shows_hold (i : Item) (h : i.holdText ≠ "") :
    ∃ a b : String, readItem i = a ++ ("\nheld decision (key " ++ toString i.holdKey ++ "):\n") ++ i.holdText ++ b := by
  refine ⟨"#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: " ++ i.doneWhen ++ "\nverdict: " ++ i.verdict ++ "\nsteward report:\n" ++ i.report, "", ?_⟩
  simp [readItem, h, String.append_assoc]

theorem readItem_no_hold (i : Item) (h : i.holdText = "") :
    readItem i = "#" ++ toString i.issue ++ " " ++ i.title ++ " (" ++ Refusal.stageName i.stage ++ ")\nIntent: " ++ i.intent ++ "\nDone when: " ++ i.doneWhen ++ "\nverdict: " ++ i.verdict ++ "\nsteward report:\n" ++ i.report := by
  simp [readItem, h]

end LungSpec.ChiefShow
