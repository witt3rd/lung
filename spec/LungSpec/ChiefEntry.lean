import Lean.Data.Json
import LungSpec.ChiefPlan
import LungSpec.ChiefSettle
import LungSpec.Projection
import LungSpec.Away
/-! # The chief's door, its memory and its principal's channel, as pure functions (glue B4: the last of `Chief`'s deciding code)

After `ChiefPlan` took the verbs' effects, the chief's handler still decided six things in I/O code: how a call's JSON is read (`argView`) and which call it is
(`Chief.call`), which of the world's reads a call needs (the ledger, the proof of landing), which steward command starts a member (`stewardCmd`), which journal
lines are the queue and what the next hold key is (`Chief.open`), whether a status note is written while the principal is away (`Chief.notify`), and what the
principal's channel changes (`Chief.resolutions`). Here each is a function. The handler reads files and the environment, hands the bytes over, and performs what comes back.

* **A call's JSON is read by shape** (`argOf_str`, `argOf_num`, `argOf_null`): a string is a text, a number is its printed form, an absent key is missing.
  **A call whose arguments are not JSON is parsed with no arguments** (`callOf_not_json`), so the guard refuses it the way it refuses a call without arguments.
* **The reads are the call's** (`reads_asks_iff`, `reads_landed_iff`): the ledger is listed for `take_ask` and `list_asks` only, the proof of landing is
  fetched for `close_ask` only (`gh` is never run for another verb).
* **A steward starts from the same build as its chief** (`stewardCmdOf_env`, `stewardCmdOf_deleted`, `stewardCmdOf_live`): the environment's command wins; else the
  running binary, or `/proc/self/exe` when its path reads "(deleted)".
* **The queue is the journal's last word** (`queueOf`): one record per ask (`queueOf_issues_nodup`), each a line the journal holds and `Item.ofJson` accepts
  (`mem_queueOf`), the last record of an ask wins (`queueOf_last_wins`), and the next hold key is above the key of every record the journal ever held, also
  of an ask replaced later (`queueOf_nextKey_above`: a resolved hold's key is never given again).
* **A note is written exactly when it is surfaced** (`noteIf_iff`): never for progress while the principal is away, always when they are present or the notice is urgent.
* **The principal's channel changes what it says and no more** (`resolutions_away`, `resolutions_steps`): the presence changes when the channel disagrees with the
  chief, and is recorded and worded as `ChiefSettle` says; a resolution is carried out for an ask that is awaiting a decision and whose file holds an answer, once,
  with the state `Chief.resolve` reaches, the record's hold text cleared, the progress note and the message that names the key and the ask (`resolutions_none`:
  with no file there is nothing to do; `step_save_cleared`).

What is **not** proved: that the handler reads every file the spec asks for, and writes what the plan says in order (it is one `for` over the steps); that
`away.txt` and `resolutions/` are only written by the principal's channel. `impl/Lung/ChiefEntryCheck.lean` pins each function against the handler code it replaced. -/
open Lean

namespace LungSpec.ChiefEntry
open LungSpec LungSpec.ChiefCalls LungSpec.ChiefPlan LungSpec.Records

/-! ### The door -/

/-- What a call's JSON says of one argument: its shape and nothing else (what it means is `CallGuard`'s). -/
def argOf (j : Json) (k : String) : CallGuard.ArgVal :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => .num n.toString
  | some (.str s) => .str s
  | some _ => .other
  | none => .missing

/-- **Which call it is**: the tool's name and its arguments' JSON through the guard over the one table (`times`: how often this exact call was made before). -/
def callOf (name args : String) (times : Nat) : Except CallGuard.Refused Call :=
  parse name ((Json.parse args).toOption.map fun j k => argOf j k) times

theorem argOf_str (k s : String) : argOf (Json.mkObj [(k, Json.str s)]) k = .str s := by
  have := mkObj_get [(k, Json.str s)] [k] rfl (by simp) (v := Json.str s) (k := k) (by simp)
  unfold argOf
  rw [this]
  rfl

theorem argOf_num (k : String) (n : JsonNumber) : argOf (Json.mkObj [(k, Json.num n)]) k = .num n.toString := by
  have := mkObj_get [(k, Json.num n)] [k] rfl (by simp) (v := Json.num n) (k := k) (by simp)
  unfold argOf
  rw [this]
  rfl

theorem argOf_null (k : String) : argOf Json.null k = .missing := by
  rfl

/-- **A call whose arguments are not JSON has none.** -/
theorem callOf_not_json (name args : String) (times : Nat) (e : String) (h : Json.parse args = .error e) :
    callOf name args times = parse name none times := by
  unfold callOf
  rw [h]
  rfl

/-! ### What the world must be read for -/

/-- The reads a call needs. -/
structure Reads where
  asks   : Bool   -- the ledger's open asks
  landed : Bool   -- the proof that the work landed (`git fetch`, `gh`)

def reads (c : Call) : Reads := { asks := Call.needsAsk c, landed := Call.needsLanded c }

theorem reads_asks_iff (c : Call) : (reads c).asks = true ↔ (∃ n, c = .take n) ∨ c = .listAsks := by
  cases c <;> simp [reads, Call.needsAsk]

theorem reads_landed_iff (c : Call) : (reads c).landed = true ↔ ∃ n, c = .close n := by
  cases c <;> simp [reads, Call.needsLanded]

/-- The ledger's ask a call is about (its title, Intent and Done when), from the listing the handler read. -/
def askOf (issue : Option Nat) (lines : List ChiefShow.AskLine) : Option (String × String × String) :=
  (issue.bind fun n => lines.find? (·.issue == n)).map fun a => (a.title, a.intent, a.doneWhen)

/-- The context of a plan, with the ask the call is about taken from the listing. -/
def withAsk (x : Ctx) (issue : Option Nat) : Ctx := { x with ask := askOf issue x.asks }

theorem askOf_none (lines : List ChiefShow.AskLine) : askOf none lines = none := rfl

/-! ### How a member is started -/

/-- The command that starts a steward or a validator-less member: `LUNG_STEWARD_CMD` when set; else this binary, read as `/proc/self/exe` when it was rebuilt
while running (its path then reads "... (deleted)"), so a steward always starts from the same build as its chief. -/
def stewardCmdOf (env : Option String) (self : String) : String :=
  match env with
  | some c => c
  | none => if self.endsWith " (deleted)" then "/proc/self/exe" else self

theorem stewardCmdOf_env (c self : String) : stewardCmdOf (some c) self = c := rfl

theorem stewardCmdOf_deleted (self : String) (h : self.endsWith " (deleted)" = true) : stewardCmdOf none self = "/proc/self/exe" := by
  simp [stewardCmdOf, h]

theorem stewardCmdOf_live (self : String) (h : self.endsWith " (deleted)" = false) : stewardCmdOf none self = self := by
  simp [stewardCmdOf, h]

/-! ### The queue a journal rebuilds -/

/-- A journal line as an ask record: JSON that `Item.ofJson` accepts. -/
def Item.ofLine (l : String) : Option Item := (Json.parse l).toOption.bind Item.ofJson

/-- The chief's queue and the next hold key. -/
structure Queue where
  items   : List Item
  nextKey : Nat

/-- One more journal line: a record replaces the queue's record of the same ask (and goes last); the key counter passes the key of every record, not just the last of each ask. -/
def queueStep (q : Queue) (l : String) : Queue :=
  match Item.ofLine l with
  | some i => { items := q.items.filter (·.issue != i.issue) ++ [i], nextKey := max q.nextKey (i.holdKey + 1) }
  | none => q

/-- **The queue**: the last record written for each ask, and a key counter above every key the journal ever recorded. -/
def queueOf (past : List String) : Queue := past.foldl queueStep { items := [], nextKey := 1 }

theorem queueStep_issues_nodup (q : Queue) (l : String) (h : (q.items.map (·.issue)).Nodup) : ((queueStep q l).items.map (·.issue)).Nodup := by
  unfold queueStep
  split
  · rename_i r _
    simp only
    rw [List.map_append, List.nodup_append]
    refine ⟨(h.sublist (List.Sublist.map _ (List.filter_sublist))), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_filter, List.mem_singleton] at ha hb
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := ha
    obtain ⟨a, rfl, rfl⟩ := hb
    simpa using hx
  · exact h

/-- **One record per ask.** -/
theorem queueOf_issues_nodup (past : List String) : ((queueOf past).items.map (·.issue)).Nodup := by
  have : ∀ (l : List String) (q : Queue), (q.items.map (·.issue)).Nodup → (((l.foldl queueStep q)).items.map (·.issue)).Nodup := by
    intro l
    induction l with
    | nil => intro q h; exact h
    | cons x xs ih => intro q h; exact ih _ (queueStep_issues_nodup q x h)
  exact this past _ (by simp)

/-- **Nothing is invented**: every record of the queue is a line of the journal that reads as one. -/
theorem mem_queueOf (past : List String) (i : Item) (h : i ∈ (queueOf past).items) : ∃ l ∈ past, Item.ofLine l = some i := by
  have : ∀ (l : List String) (q : Queue), i ∈ (l.foldl queueStep q).items → i ∈ q.items ∨ ∃ x ∈ l, Item.ofLine x = some i := by
    intro l
    induction l with
    | nil => intro q h; exact .inl h
    | cons x xs ih =>
      intro q h
      rcases ih _ h with h | h
      · unfold queueStep at h
        split at h
        · rename_i r' hr'
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at h
          rcases h with ⟨h, _⟩ | rfl
          · exact .inl h
          · exact .inr ⟨x, by simp, hr'⟩
        · exact .inl h
      · obtain ⟨y, hy, e⟩ := h
        exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
  rcases this past _ h with h | h
  · simp at h
  · exact h

/-- **The last record wins**: after a line that reads as a record of an ask, the queue's record of that ask is that one. -/
theorem queueOf_last_wins (past : List String) (l : String) (i : Item) (h : Item.ofLine l = some i) :
    ((queueOf (past ++ [l])).items).find? (·.issue == i.issue) = some i := by
  simp only [queueOf, List.foldl_append, List.foldl_cons, List.foldl_nil, queueStep, h]
  rw [List.find?_append]
  have : (List.filter (fun x => x.issue != i.issue) (past.foldl queueStep { items := [], nextKey := 1 }).items).find? (·.issue == i.issue) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_filter] at hx
    simpa using hx.2
  simp [this]

theorem queueStep_skip (q : Queue) (l : String) (h : Item.ofLine l = none) : queueStep q l = q := by
  simp [queueStep, h]

theorem queueStep_nextKey_le (q : Queue) (l : String) : q.nextKey ≤ (queueStep q l).nextKey := by
  unfold queueStep
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

theorem foldl_nextKey_le (l : List String) (q : Queue) : q.nextKey ≤ (l.foldl queueStep q).nextKey := by
  induction l generalizing q with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (queueStep_nextKey_le q x) (ih _)

theorem queueStep_nextKey_above (q : Queue) (l : String) (i : Item) (h : Item.ofLine l = some i) : i.holdKey < (queueStep q l).nextKey := by
  unfold queueStep
  simp only [h]
  omega

/-- **A hold key is never given twice**: the counter is above the key of every record the journal held, whether or not a later record replaced it. -/
theorem queueOf_nextKey_above (past : List String) (l : String) (i : Item) (hl : l ∈ past) (h : Item.ofLine l = some i) :
    i.holdKey < (queueOf past).nextKey := by
  have : ∀ (ls : List String) (q : Queue), l ∈ ls → i.holdKey < (ls.foldl queueStep q).nextKey := by
    intro ls
    induction ls with
    | nil => intro q hm; cases hm
    | cons x xs ih =>
      intro q hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.lt_of_lt_of_le (queueStep_nextKey_above q l i h) (foldl_nextKey_le xs _)
      · exact ih _ hm
  exact this past _ hl

theorem queueOf_nextKey_pos (past : List String) : 1 ≤ (queueOf past).nextKey :=
  foldl_nextKey_le past { items := [], nextKey := 1 }

/-! ### The status note -/

/-- The note to write to the ledger: the notice's text for the ask, when it is surfaced (`surfaced`: the principal is present, or the notice is urgent). -/
def noteIf (away : Bool) (n : Notice) (issue : Nat) (text : String) : Option (Nat × String) :=
  if surfaced away n then some (issue, text) else none

theorem noteIf_iff (away : Bool) (n : Notice) (issue : Nat) (text : String) (r : Nat × String) :
    noteIf away n issue text = some r ↔ surfaced away n = true ∧ r = (issue, text) := by
  unfold noteIf
  by_cases h : surfaced away n = true <;> simp [h, eq_comm]

theorem noteIf_progress_away (issue : Nat) (text : String) : noteIf true .progress issue text = none := by
  simp [noteIf, away_silences_progress]

/-! ### The principal's channel -/

/-- The resolutions to look for: for each ask awaiting a decision, the file its answer is written to. -/
def wanted (items : List Item) : List (Nat × String) :=
  (items.filter fun i => ChiefSettle.awaiting i.stage i.holdKey).map fun i => (i.issue, ChiefSettle.resolutionFile i.holdKey)

/-- Write a record to the queue: it replaces the ask's record and goes last (`Chief.save`). -/
def saveItem (items : List Item) (i : Item) : List Item := items.filter (·.issue != i.issue) ++ [i]

/-- What one resolution does: the state to write back, the record to save (its hold text cleared), the progress note and the message to the chief. -/
structure Step where
  state   : Chief.State
  save    : Option Item
  note    : Notice × Nat × String
  message : String

/-- The resolutions of the asks awaiting a decision whose file holds an answer, in the queue's order. Each one acts on the queue as the one before left it. -/
def steps (maxItems : Nat) (running : List (Nat × String)) (answers : List (Nat × String)) : List Item → List Item → Nat → List Step
  | [], _, _ => []
  | i :: rest, items, nk =>
    match (if ChiefSettle.awaiting i.stage i.holdKey then answers.lookup i.issue else none) with
    | none => steps maxItems running answers rest items nk
    | some raw =>
      let answer := raw.trimAscii.toString
      let st' := Chief.resolve (Projection.chiefState maxItems nk items running) i.issue
      let items1 := (Projection.chiefSync items st').foldl saveItem items
      let save := (items1.find? (·.issue == i.issue)).map fun x => { x with holdText := "" }
      let items2 := match save with | some x => saveItem items1 x | none => items1
      { state := st', save, note := (.progress, i.issue, ChiefSettle.resolvedNote i.holdKey answer),
        message := ChiefSettle.resolvedMessage i.holdKey i.issue answer } :: steps maxItems running answers rest items2 (max nk st'.nextKey)

/-- What the principal's channel asks of the handler. -/
structure Resolutions where
  away  : Option (Bool × String)   -- the presence changed: its new value and the word for the journal
  steps : List Step

/-- The messages to the chief: the presence's wording, then each resolution's. -/
def Resolutions.messages (r : Resolutions) : List String := (r.away.map fun a => ChiefSettle.awayWording a.1).toList ++ r.steps.map (·.message)

/-- **The principal's channel**: `awayFile` is the text of `away.txt` (none: no file), `answers` the text of each awaited resolution file that exists. -/
def resolutions (maxItems nextKey : Nat) (items : List Item) (running : List (Nat × String)) (away : Bool) (awayFile : Option String)
    (answers : List (Nat × String)) : Resolutions :=
  { away := (awayFile.bind (ChiefSettle.awayChange away ·)).map fun b => (b, ChiefSettle.awayRecord b),
    steps := steps maxItems running answers items items nextKey }

/-- **The presence changes only when the channel disagrees with the chief**, and then it records what the channel says. -/
theorem resolutions_away (m k : Nat) (items : List Item) (run : List (Nat × String)) (away : Bool) (f : Option String) (as : List (Nat × String)) (b : Bool) (r : String) :
    (resolutions m k items run away f as).away = some (b, r) ↔ ∃ t, f = some t ∧ ChiefSettle.awayChange away t = some b ∧ r = ChiefSettle.awayRecord b := by
  cases f with
  | none => simp [resolutions]
  | some t =>
    cases hc : ChiefSettle.awayChange away t <;> simp [resolutions, hc, eq_comm] <;> (rintro rfl; exact Iff.rfl)

/-- **No file, nothing to do**: with no answer on disk the channel changes no ask. -/
theorem resolutions_none (m k : Nat) (items : List Item) (run : List (Nat × String)) (away : Bool) (f : Option String) :
    (resolutions m k items run away f []).steps = [] := by
  have : ∀ (l : List Item) (its : List Item) (nk : Nat), steps m run [] l its nk = [] := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i rest ih => intro its nk; simp [steps, ih]
  exact this _ _ _

/-- **A resolution is carried out for an ask awaiting a decision, whose file holds an answer**, and it is worded with the key, the ask and the answer. -/
theorem resolutions_steps (m k : Nat) (items : List Item) (run : List (Nat × String)) (away : Bool) (f : Option String) (as : List (Nat × String)) (s : Step)
    (h : s ∈ (resolutions m k items run away f as).steps) :
    ∃ i ∈ items, ChiefSettle.awaiting i.stage i.holdKey = true ∧ ∃ raw, as.lookup i.issue = some raw ∧
      s.message = ChiefSettle.resolvedMessage i.holdKey i.issue raw.trimAscii.toString ∧
      s.note = (.progress, i.issue, ChiefSettle.resolvedNote i.holdKey raw.trimAscii.toString) := by
  have key : ∀ (l : List Item) (its : List Item) (nk : Nat), s ∈ steps m run as l its nk →
      ∃ i ∈ l, ChiefSettle.awaiting i.stage i.holdKey = true ∧ ∃ raw, as.lookup i.issue = some raw ∧
        s.message = ChiefSettle.resolvedMessage i.holdKey i.issue raw.trimAscii.toString ∧
        s.note = (.progress, i.issue, ChiefSettle.resolvedNote i.holdKey raw.trimAscii.toString) := by
    intro l
    induction l with
    | nil => intro its nk h; simp [steps] at h
    | cons i rest ih =>
      intro its nk h
      unfold steps at h
      split at h
      · rename_i hn
        obtain ⟨j, hj, r⟩ := ih _ _ h
        exact ⟨j, List.mem_cons_of_mem _ hj, r⟩
      · rename_i raw hr
        rcases List.mem_cons.mp h with rfl | h
        · by_cases ha : ChiefSettle.awaiting i.stage i.holdKey = true
          · simp only [ha, ite_true] at hr
            exact ⟨i, List.mem_cons_self .., ha, raw, hr, rfl, rfl⟩
          · simp [ha] at hr
        · obtain ⟨j, hj, r⟩ := ih _ _ h
          exact ⟨j, List.mem_cons_of_mem _ hj, r⟩
  exact key items items k h

/-- **The record saved by a resolution has no hold text**, and it is the ask's own. -/
theorem steps_save_cleared (m : Nat) (run : List (Nat × String)) (as : List (Nat × String)) (s : Step) (x : Item) :
    ∀ (l : List Item) (its : List Item) (nk : Nat), s ∈ steps m run as l its nk → s.save = some x → x.holdText = "" := by
  intro l
  induction l with
  | nil => intro its nk h; simp [steps] at h
  | cons i rest ih =>
    intro its nk h hs
    unfold steps at h
    split at h
    · exact ih _ _ h hs
    · rcases List.mem_cons.mp h with rfl | h
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨y, _, rfl⟩ := hs
        rfl
      · exact ih _ _ h hs

theorem step_save_cleared (m k : Nat) (items : List Item) (run : List (Nat × String)) (away : Bool) (f : Option String) (as : List (Nat × String)) (s : Step) (x : Item)
    (h : s ∈ (resolutions m k items run away f as).steps) (hs : s.save = some x) : x.holdText = "" :=
  steps_save_cleared m run as s x items items k h hs

end LungSpec.ChiefEntry
