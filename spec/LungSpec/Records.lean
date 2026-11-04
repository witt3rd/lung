import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import LungSpec.Delegation
import LungSpec.Refusal
import LungSpec.Cli
/-! # The fleet's records: what the ledgers and the authority files say, and how they are read back

The steward's task table (`Rec`), the chief's queue (`Item`) and the principal's authority token (`Token`) are persisted as JSON: a task or an ask
is **the last record written for it** (a projection of the agent's journal), and a grant is a file only the principal's channel writes. They used to
be encoded and decoded by the I/O handlers (`Fleet.Rec.ofJson`, `Chief.Item.ofJson`, `loadTokens`, the stage and act string tables): about 2,500
expression nodes of trusted, unproved parsing. What a record *means* when it is read back is the machine's decision, so it is here, pure and total.

What is proved:

* **Round trips**: `rec_roundtrip`, `item_roundtrip`, `token_roundtrip`. What the machine writes, it reads back, field for field (at the level of JSON
  values: turning a value into bytes and back is Lean's library, the toolchain). A restart therefore rebuilds the table it left.
* **The string tables are bijections**: the stage's (`Stage.ofName_stageName`, `Stage.stageName_ofName`); the act's are `LungSpec.Cli`'s (`actOfName_actName`, `actOfName_privileged`), which the token file shares.
* **A record with an unknown stage is refused, never resurrected** (`Rec.ofJson_unknown_stage`, `Item.ofJson_unknown_stage`, and the converse
  `Rec.ofJson_stage`: a decoded stage is exactly the one the record names). The driver's old table ended `| _ => .spawned`, so a corrupt, truncated
  or newer-than-us record silently came back as a task that had never started (and could be assigned again). **This is a behaviour change, and the
  only one**: the golden test (`impl/Lung/RecordsCheck.lean`) pins every byte written and every legacy line read.
* **A token never carries an action the principal did not name** (`Token.ofJson_grantable`): an unknown or non-authority action string in a token
  file is dropped (fewer rights, never more), and `ordinary` (which needs no authority) is not a grantable word, so it never reads back as one.

What is **not** proved: that the fields hold what their names say (a goal is any string); that a file on disk is what the principal wrote (the
authority directory's permissions are the handler's, and the jail's); that Lean's `Json.compress`/`Json.parse` are inverse (the toolchain). -/
open Lean

namespace LungSpec

/-! ### The stage and act string tables -/

instance : Inhabited Stage := ⟨.spawned⟩

/-- Every stage of the ladder. -/
def Stage.all : List Stage := [.spawned, .assigned, .active, .held, .stalled, .done, .failed, .retired]

theorem Stage.mem_all (s : Stage) : s ∈ Stage.all := by cases s <;> simp [Stage.all]

/-- The stage a name stands for. `none` for a word that names no stage: there is no default. -/
def Stage.ofName (n : String) : Option Stage := Stage.all.find? fun s => Refusal.stageName s == n

theorem Stage.ofName_stageName (s : Stage) : Stage.ofName (Refusal.stageName s) = some s := by
  cases s <;> decide

theorem Stage.stageName_ofName {n : String} {s : Stage} (h : Stage.ofName n = some s) : Refusal.stageName s = n := by
  have := List.find?_some h
  simpa using this

/-- A word is refused exactly when no stage has that name. -/
theorem Stage.ofName_eq_none (n : String) : Stage.ofName n = none ↔ ∀ s, Refusal.stageName s ≠ n := by
  unfold Stage.ofName
  rw [List.find?_eq_none]
  constructor
  · intro h s hs; have := h s (Stage.mem_all s); simp_all
  · intro h s _ hb; exact h s (by simpa using hb)

-- The act words are `LungSpec.Cli`'s (`actName`, `actOfName`: the principal's vocabulary, `ordinary` has none); they are the words of an authority file too.

/-! ### Reading a JSON object field by field

The decoders are lenient exactly where the journal always was: a missing or mistyped *optional* field reads as its default (`""`, `0`, `false`);
the identifying field and (since this module) the stage are required. These helpers are the reads. -/

/-- A string field, `""` if it is missing or not a string. -/
def jstr (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""

/-- A natural-number field, `0` if it is missing or not a natural number. -/
def jnat (j : Json) (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0

/-- A boolean field, `false` if it is missing or not a boolean. -/
def jbool (j : Json) (k : String) : Bool := ((j.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD false

/-- A required natural-number field. -/
def jreq (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

theorem getNat_coe (n : Nat) : (n : Json).getNat? = .ok n := by unfold Json.getNat?; rfl

/-! ### The authority token -/

/-- One action of a token file: the word, if it names a grantable action. -/
def Act.ofJson (j : Json) : Option Act := j.getStr?.toOption.bind Cli.actOfName

def Token.toJson (t : Token) : Json :=
  Json.mkObj [("project", t.project), ("request", t.request),
    ("actions", Json.arr (t.actions.toArray.map fun a => Json.str (Cli.actName a)))]

/-- Read a token file. Needs a project and a request (numbers); the actions are the ones it names that are grantable (a missing list is
no actions, an unknown word is dropped). -/
def Token.ofJson (j : Json) : Option Token := do
  let p ← jreq j "project"
  let r ← jreq j "request"
  let as := ((j.getObjVal? "actions").toOption.bind (·.getArr?.toOption)).getD #[]
  pure ⟨p, r, as.toList.filterMap Act.ofJson⟩

theorem Act.ofJson_name (a : Act) (h : a ≠ .ordinary) : Act.ofJson (Json.str (Cli.actName a)) = some a := by
  have := Cli.actOfName_actName a h
  simp [Act.ofJson, Json.getStr?, Except.toOption, pure, Except.pure, this]

theorem filterMap_ofJson_name (as : List Act) (h : ∀ a ∈ as, a ≠ .ordinary) :
    as.filterMap (fun a => Act.ofJson (Json.str (Cli.actName a))) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha := Act.ofJson_name a (h a (List.mem_cons_self ..))
    rw [List.filterMap_cons, ha]
    simp only
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem token_roundtrip (t : Token) (h : ∀ a ∈ t.actions, a ≠ .ordinary) : Token.ofJson t.toJson = some t := by
  obtain ⟨p, r, as⟩ := t
  have key := filterMap_ofJson_name as h
  have e1 : (Token.toJson ⟨p, r, as⟩).getObjVal? "project" = .ok (p : Json) := rfl
  have e2 : (Token.toJson ⟨p, r, as⟩).getObjVal? "request" = .ok (r : Json) := rfl
  have e3 : (Token.toJson ⟨p, r, as⟩).getObjVal? "actions" = .ok (Json.arr (as.toArray.map fun a => Json.str (Cli.actName a))) := rfl
  simp only [Token.ofJson, jreq, e1, e2, e3, Except.toOption, Option.bind, getNat_coe, Json.getArr?]
  simp only [Array.toList_map, List.filterMap_map, Function.comp_def, pure, Except.pure, Option.getD, bind, Option.bind]
  simp only [Act.ofJson] at key ⊢
  rw [key]

theorem Act.ofJson_needsAuthority {j : Json} {a : Act} (h : Act.ofJson j = some a) : a.needsAuthority = true := by
  unfold Act.ofJson at h
  cases hs : j.getStr?.toOption with
  | none => simp [hs] at h
  | some n => simp only [hs, Option.bind] at h; exact Cli.actOfName_privileged _ _ h

/-- A decoded token carries only actions that need authority: nothing the file says can add a right the principal did not name. -/
theorem Token.ofJson_grantable {j : Json} {t : Token} (h : Token.ofJson j = some t) : ∀ a ∈ t.actions, a.needsAuthority = true := by
  cases hp : jreq j "project" with
  | none => simp [Token.ofJson, hp, bind, Option.bind] at h
  | some p =>
    cases hr : jreq j "request" with
    | none => simp [Token.ofJson, hp, hr, bind, Option.bind] at h
    | some r =>
      simp only [Token.ofJson, hp, hr, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      intro a ha
      obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp ha
      exact Act.ofJson_needsAuthority hx

/-! ### The steward's task record -/

namespace Records

/-- One task in the steward's table: the brief it was given, where it stands on the ladder, who is doing it, and what came back. -/
structure Rec where
  id        : Nat
  goal      : String
  doneWhen  : String
  delivery  : String
  autonomy  : String
  stage     : Stage
  author    : Nat
  worktree  : String := ""
  crewDone  : Bool := false
  report    : String := ""
  verdict   : String := ""
  pr        : String := ""
  deriving Inhabited

def Rec.fields (r : Rec) : List (String × Json) :=
  [("id", r.id), ("goal", r.goal), ("done_when", r.doneWhen), ("delivery", r.delivery),
    ("autonomy", r.autonomy), ("stage", Refusal.stageName r.stage), ("author", r.author), ("worktree", r.worktree),
    ("crew_done", r.crewDone), ("report", r.report), ("verdict", r.verdict), ("pr", r.pr)]

def Rec.toJson (r : Rec) : Json := Json.mkObj r.fields

/-- Read a task record. It needs its `id` and a stage that is the name of one; every other field reads as its default when missing. A record with
any other stage (or none) is **refused**: it is not a task at some default stage. -/
def Rec.ofJson (j : Json) : Option Rec := do
  let id ← jreq j "id"
  let stage ← Stage.ofName (jstr j "stage")
  pure { id, goal := jstr j "goal", doneWhen := jstr j "done_when", delivery := jstr j "delivery", autonomy := jstr j "autonomy",
         stage, author := jnat j "author", worktree := jstr j "worktree", crewDone := jbool j "crew_done",
         report := jstr j "report", verdict := jstr j "verdict", pr := jstr j "pr" }

/-- The spec's task for a record (the fields `Task.step` looks at). -/
def Rec.task (r : Rec) : Task :=
  { stage := r.stage, author := if r.author == 0 then none else some r.author }

/-! ### The chief's queue item -/

/-- One ask in the chief's record. -/
structure Item where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String
  stage    : Stage
  steward  : Nat := 0
  holdKey  : Nat := 0
  holdText : String := ""
  report   : String := ""
  verdict  : String := ""
  restarts : Nat := 0        -- times the steward process was started again after it died
  ref      : String := ""   -- the branch that holds the delivered work (set when it is verified)
  pr       : String := ""   -- the pull request that delivers it (set when it is verified): landed means this pull request is MERGED

def Item.fields (i : Item) : List (String × Json) :=
  [("issue", i.issue), ("title", i.title), ("intent", i.intent), ("done_when", i.doneWhen),
    ("stage", Refusal.stageName i.stage), ("steward", i.steward), ("hold_key", i.holdKey), ("hold_text", i.holdText),
    ("report", i.report), ("verdict", i.verdict), ("restarts", i.restarts), ("ref", i.ref), ("pr", i.pr)]

def Item.toJson (i : Item) : Json := Json.mkObj i.fields

/-- Read an ask record: as `Rec.ofJson`, it needs its `issue` and a real stage, and refuses any other. -/
def Item.ofJson (j : Json) : Option Item := do
  let issue ← jreq j "issue"
  let stage ← Stage.ofName (jstr j "stage")
  pure { issue, title := jstr j "title", intent := jstr j "intent", doneWhen := jstr j "done_when", stage,
         steward := jnat j "steward", holdKey := jnat j "hold_key", holdText := jstr j "hold_text", report := jstr j "report",
         verdict := jstr j "verdict", restarts := jnat j "restarts", ref := jstr j "ref", pr := jstr j "pr" }

def Item.task (i : Item) : Task :=
  { stage := i.stage, key := if i.holdKey == 0 then none else some i.holdKey, author := if i.steward == 0 then none else some i.steward }

/-! ### The theorems -/

/-- A key of an object built by `Json.mkObj` reads back its value, when the keys are distinct. (Proved once, for every key, so that no
record's round trip has to evaluate Lean's tree of keys.) -/
theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    subst hk
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hl
    exact hl.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  have := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k) (by simp) hp hm
  simp only [Json.mkObj, Json.getObjVal?]
  have h2 : (Std.TreeMap.Raw.ofList l compare).get? k = some v := this
  rw [h2]; rfl

def Rec.keys : List String :=
  ["id", "goal", "done_when", "delivery", "autonomy", "stage", "author", "worktree", "crew_done", "report", "verdict", "pr"]

def Item.keys : List String :=
  ["issue", "title", "intent", "done_when", "stage", "steward", "hold_key", "hold_text", "report", "verdict", "restarts", "ref", "pr"]

theorem Rec.get {r : Rec} {k : String} {v : Json} (hm : (k, v) ∈ r.fields) : r.toJson.getObjVal? k = .ok v :=
  mkObj_get r.fields Rec.keys rfl (by decide) hm

theorem Item.get {i : Item} {k : String} {v : Json} (hm : (k, v) ∈ i.fields) : i.toJson.getObjVal? k = .ok v :=
  mkObj_get i.fields Item.keys rfl (by decide) hm

theorem jstr_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : jstr j k = s := by
  simp [jstr, h, Json.getStr?, Except.toOption, pure, Except.pure]

theorem jnat_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jnat j k = n := by
  simp [jnat, h, getNat_coe, Except.toOption]

theorem jbool_of {j : Json} {k : String} {b : Bool} (h : j.getObjVal? k = .ok (Json.bool b)) : jbool j k = b := by
  simp [jbool, h, Json.getBool?, Except.toOption, pure, Except.pure]

theorem jreq_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jreq j k = some n := by
  simp [jreq, h, getNat_coe, Except.toOption]

/-- What the machine writes for a task, it reads back. -/
theorem rec_roundtrip (r : Rec) : Rec.ofJson r.toJson = some r := by
  have h0 : (r.toJson).getObjVal? "id" = .ok (r.id : Json) := Rec.get (by simp [Rec.fields])
  have h1 : (r.toJson).getObjVal? "goal" = .ok (Json.str r.goal) := Rec.get (by simp [Rec.fields])
  have h2 : (r.toJson).getObjVal? "done_when" = .ok (Json.str r.doneWhen) := Rec.get (by simp [Rec.fields])
  have h3 : (r.toJson).getObjVal? "delivery" = .ok (Json.str r.delivery) := Rec.get (by simp [Rec.fields])
  have h4 : (r.toJson).getObjVal? "autonomy" = .ok (Json.str r.autonomy) := Rec.get (by simp [Rec.fields])
  have h5 : (r.toJson).getObjVal? "stage" = .ok (Json.str (Refusal.stageName r.stage)) := Rec.get (by simp [Rec.fields])
  have h6 : (r.toJson).getObjVal? "author" = .ok (r.author : Json) := Rec.get (by simp [Rec.fields])
  have h7 : (r.toJson).getObjVal? "worktree" = .ok (Json.str r.worktree) := Rec.get (by simp [Rec.fields])
  have h8 : (r.toJson).getObjVal? "crew_done" = .ok (Json.bool r.crewDone) := Rec.get (by simp [Rec.fields])
  have h9 : (r.toJson).getObjVal? "report" = .ok (Json.str r.report) := Rec.get (by simp [Rec.fields])
  have h10 : (r.toJson).getObjVal? "verdict" = .ok (Json.str r.verdict) := Rec.get (by simp [Rec.fields])
  have h11 : (r.toJson).getObjVal? "pr" = .ok (Json.str r.pr) := Rec.get (by simp [Rec.fields])
  simp only [Rec.ofJson, jreq_of h0, jstr_of h1, jstr_of h2, jstr_of h3, jstr_of h4, jstr_of h5, jnat_of h6, jstr_of h7, jbool_of h8, jstr_of h9, jstr_of h10, jstr_of h11, Stage.ofName_stageName]
  rfl

/-- What the machine writes for an ask, it reads back. -/
theorem item_roundtrip (i : Item) : Item.ofJson i.toJson = some i := by
  have h0 : (i.toJson).getObjVal? "issue" = .ok (i.issue : Json) := Item.get (by simp [Item.fields])
  have h1 : (i.toJson).getObjVal? "title" = .ok (Json.str i.title) := Item.get (by simp [Item.fields])
  have h2 : (i.toJson).getObjVal? "intent" = .ok (Json.str i.intent) := Item.get (by simp [Item.fields])
  have h3 : (i.toJson).getObjVal? "done_when" = .ok (Json.str i.doneWhen) := Item.get (by simp [Item.fields])
  have h4 : (i.toJson).getObjVal? "stage" = .ok (Json.str (Refusal.stageName i.stage)) := Item.get (by simp [Item.fields])
  have h5 : (i.toJson).getObjVal? "steward" = .ok (i.steward : Json) := Item.get (by simp [Item.fields])
  have h6 : (i.toJson).getObjVal? "hold_key" = .ok (i.holdKey : Json) := Item.get (by simp [Item.fields])
  have h7 : (i.toJson).getObjVal? "hold_text" = .ok (Json.str i.holdText) := Item.get (by simp [Item.fields])
  have h8 : (i.toJson).getObjVal? "report" = .ok (Json.str i.report) := Item.get (by simp [Item.fields])
  have h9 : (i.toJson).getObjVal? "verdict" = .ok (Json.str i.verdict) := Item.get (by simp [Item.fields])
  have h10 : (i.toJson).getObjVal? "restarts" = .ok (i.restarts : Json) := Item.get (by simp [Item.fields])
  have h11 : (i.toJson).getObjVal? "ref" = .ok (Json.str i.ref) := Item.get (by simp [Item.fields])
  have h12 : (i.toJson).getObjVal? "pr" = .ok (Json.str i.pr) := Item.get (by simp [Item.fields])
  simp only [Item.ofJson, jreq_of h0, jstr_of h1, jstr_of h2, jstr_of h3, jstr_of h4, jnat_of h5, jnat_of h6, jstr_of h7, jstr_of h8, jstr_of h9, jnat_of h10, jstr_of h11, jstr_of h12, Stage.ofName_stageName]
  rfl

/-- **The defect closed.** A record whose stage names no stage is refused: it is not read back as a task that never started. -/
theorem Rec.ofJson_unknown_stage {j : Json} (h : Stage.ofName (jstr j "stage") = none) : Rec.ofJson j = none := by
  simp only [Rec.ofJson, h, bind, Option.bind]
  cases jreq j "id" <;> rfl

theorem Item.ofJson_unknown_stage {j : Json} (h : Stage.ofName (jstr j "stage") = none) : Item.ofJson j = none := by
  simp only [Item.ofJson, h, bind, Option.bind]
  cases jreq j "issue" <;> rfl

/-- A decoded task is at exactly the stage its record names. -/
theorem Rec.ofJson_stage {j : Json} {r : Rec} (h : Rec.ofJson j = some r) : Refusal.stageName r.stage = jstr j "stage" := by
  cases hi : jreq j "id" with
  | none => simp [Rec.ofJson, hi, bind, Option.bind] at h
  | some id =>
    cases hs : Stage.ofName (jstr j "stage") with
    | none => simp [Rec.ofJson, hi, hs, bind, Option.bind] at h
    | some st =>
      simp only [Rec.ofJson, hi, hs, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      exact Stage.stageName_ofName hs

theorem Item.ofJson_stage {j : Json} {i : Item} (h : Item.ofJson j = some i) : Refusal.stageName i.stage = jstr j "stage" := by
  cases hi : jreq j "issue" with
  | none => simp [Item.ofJson, hi, bind, Option.bind] at h
  | some id =>
    cases hs : Stage.ofName (jstr j "stage") with
    | none => simp [Item.ofJson, hi, hs, bind, Option.bind] at h
    | some st =>
      simp only [Item.ofJson, hi, hs, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      exact Stage.stageName_ofName hs

/-- The task the machine steps is at the record's stage. -/
theorem Rec.task_stage (r : Rec) : r.task.stage = r.stage := rfl

theorem Item.task_stage (i : Item) : i.task.stage = i.stage := rfl

/-- A hold key of `0` means no hold (keys start at 1: `LungSpec.Chief.State.nextKey`); any other is the open hold's key. -/
theorem Item.task_key (i : Item) : i.task.key = if i.holdKey = 0 then none else some i.holdKey := by
  simp [Item.task]

end Records

end LungSpec
