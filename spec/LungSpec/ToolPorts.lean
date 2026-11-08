import Lean.Data.Json
import LungSpec.JsonRead
/-! # The tool ports' words: what a port's arguments say, what `recall` answers and what a verb port logs, as functions (glue F2b)

A tool is a port (decision 0007 section 11): a name, the schema the model sees, a cheap check that the arguments fit, and a runner. `Lung.Ports` built the three ports and decided, in I/O code, what each
one reads from the arguments the model sent, which page of a stored text `recall` returns and in what words it refuses, and what a verb port says on stderr (2,000-odd expression nodes). Here each is a
function. The handler holds the store, runs the Python in the jail or calls the fleet and the chief, and says what it is given.

* **`recall` serves a page of a stored text, and only that** (`readBack_ok_iff`, `readBack_unknown`, `readBack_past_end`): a handle names a stored text or it does not, and a page is inside the text (a text of no
  characters has one empty page) or it is not; the answer is `true` exactly then, and a refusal says which of the two it was. The header names the handle, the page counted from one and the page count (`readBack_page`).
* **What the arguments say is read the same way everywhere** (`recallArgs`, `recallValid`, `pyCode`, `pyValid`): the handle and the page are natural numbers (a missing page is the first, a missing handle 0, which is
  a stored text or not), the code is a string; the machine refuses a call whose arguments do not fit before it runs (`recallValid_of`, `pyValid_of`, `pyValid_missing`), and an argument text that is not JSON reads as no arguments
  (`pyCode_bad_json`).
* **A function's name is the one its schema declares** (`schemaName`, `recall_schema_name`): the names a verb set declares, in order (`portNames`).
* **A verb's line on stderr names its set, the verb and the first 110 characters of what it answered** (`verbLog`).

What is **not** proved: that the model's arguments fit the schema (the machine refuses what does not, `valid`), that the Python ran in the jail, that the fleet's verb did what it answered (`Lung.Fleet`, `Lung.Chief`).
`impl/Lung/ToolPortsCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.ToolPorts
open Lean LungSpec
open LungSpec.Records (mkObj_get jstr_of jreq_of jnat_of)

/-! ### The names -/

/-- The name a provider's function declaration gives the function (`""` when it declares none). -/
def schemaName (entry : Json) : String :=
  ((entry.getObjVal? "function").toOption.bind fun f => (f.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD ""

/-- The declarations of a tool set: its array, or none when it is not one. -/
def declared (tools : Json) : Array Json := tools.getArr?.toOption.getD #[]

/-- The first declaration of a tool set (a port that is the set's only tool). -/
def firstDeclared (tools : Json) : Json := (declared tools)[0]!

/-- The functions a verb set declares, by name, in order. -/
def portNames (tools : Json) : List String := ((declared tools).map schemaName).toList

theorem declared_arr (xs : Array Json) : declared (Json.arr xs) = xs := rfl

theorem declared_not_arr (j : Json) (h : ∀ xs, j ≠ Json.arr xs) : declared j = #[] := by
  cases j <;> first | rfl | exact absurd rfl (h _)

/-- What a verb port says on stderr: its set (`chief`, `fleet`), the verb and the first 110 characters of the answer. -/
def verbLog (tag name msg : String) : String := s!"[{tag}] {name} -> {msg.take 110}"

/-! ### Arguments -/

/-- The code of a Python call: the string under `code`; arguments that are not JSON, or have none, read as empty. -/
def pyCode (args : String) : String :=
  match Json.parse args with
  | .ok j => jstr j "code"
  | .error _ => ""

/-- Do the arguments fit: there is a string under `code`. -/
def pyValid (j : Json) : Bool := ((j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).isSome

theorem pyValid_of (j : Json) (s : String) (h : j.getObjVal? "code" = .ok (Json.str s)) : pyValid j = true := by
  simp [pyValid, h, Json.getStr?, Except.toOption, pure, Except.pure]

theorem pyValid_missing (j : Json) (e : String) (h : j.getObjVal? "code" = .error e) : pyValid j = false := by
  simp [pyValid, h, Except.toOption]

theorem pyCode_bad_json (args e : String) (h : Json.parse args = .error e) : pyCode args = "" := by simp [pyCode, h]

theorem pyCode_of (args : String) (j : Json) (s : String) (hp : Json.parse args = .ok j) (h : j.getObjVal? "code" = .ok (Json.str s)) : pyCode args = s := by
  simp [pyCode, hp, jstr_of h]

/-- What `recall` is asked: the handle and the page (each 0 when it is missing or not a number; arguments that are not JSON read as an object with nothing in it). -/
def recallArgs (args : String) : Nat × Nat :=
  let j := (Json.parse args).toOption.getD Json.null
  (jnat j "handle", jnat j "page")

/-- Do the arguments fit: the handle is a natural number. -/
def recallValid (j : Json) : Bool := (jreq j "handle").isSome

theorem recallValid_of (j : Json) (n : Nat) (h : j.getObjVal? "handle" = .ok (n : Json)) : recallValid j = true := by
  simp [recallValid, jreq_of h]

theorem recallArgs_of (args : String) (j : Json) (n m : Nat) (hp : Json.parse args = .ok j) (h : j.getObjVal? "handle" = .ok (n : Json))
    (hg : j.getObjVal? "page" = .ok (m : Json)) : recallArgs args = (n, m) := by
  simp only [recallArgs, hp, Except.toOption, Option.getD_some]
  rw [jnat_of h, jnat_of hg]

/-! ### `recall` -/

/-- How many pages a text of `len` characters has: 2000 characters to a page, and a text with none has one empty page. -/
def pages (len : Nat) : Nat := max ((len + 1999) / 2000) 1

/-- What `recall` answers (`readBack`) for a handle and a page of the stored texts: whether it served, and the text for the model. -/
def readBack (store : Array String) (h pg : Nat) : Bool × String :=
  match store[h]? with
  | none => (false, s!"[recall: there is no stored text with handle {h}]")
  | some t =>
    let n := (t.length + 1999) / 2000
    if pg ≥ max n 1 then (false, s!"[recall: handle {h} has {n} page(s); page {pg} is past the end]")
    else (true, s!"[handle {h}, page {pg + 1} of {max n 1}]\n" ++ ((t.drop (pg * 2000)).take 2000).toString)

theorem readBack_unknown (store : Array String) (h pg : Nat) (hn : store[h]? = none) : (readBack store h pg).1 = false := by simp [readBack, hn]

theorem readBack_past_end (store : Array String) (h pg : Nat) (t : String) (hs : store[h]? = some t) (hp : pages t.length ≤ pg) : (readBack store h pg).1 = false := by
  simp only [readBack, hs, pages] at *
  simp [hp]

/-- **A page is served exactly for a stored text and a page inside it.** -/
theorem readBack_ok_iff (store : Array String) (h pg : Nat) :
    (readBack store h pg).1 = true ↔ ∃ t, store[h]? = some t ∧ pg < pages t.length := by
  unfold readBack pages
  cases hs : store[h]? with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, exists_eq_left']
    split <;> simp_all

/-- A served page says which it is and carries its 2000 characters. -/
theorem readBack_page (store : Array String) (h pg : Nat) (t : String) (hs : store[h]? = some t) (hp : pg < pages t.length) :
    (readBack store h pg).2 = s!"[handle {h}, page {pg + 1} of {pages t.length}]\n" ++ ((t.drop (pg * 2000)).take 2000).toString := by
  unfold pages at hp
  simp only [readBack, hs, pages]
  have : ¬ pg ≥ max ((t.length + 1999) / 2000) 1 := by omega
  simp [this]

/-- The declaration of `recall`, as the provider takes it. -/
def recallFunction : Json := Json.mkObj [
  ("name", "recall"),
  ("description", "Read back the full text of a message that was elided from your context (the marker names its handle). Returns one page of 2000 characters and the page count."),
  ("parameters", Json.mkObj [("type", "object"),
    ("properties", Json.mkObj [("handle", Json.mkObj [("type", "integer"), ("description", "The handle named in the elision marker")]),
                               ("page", Json.mkObj [("type", "integer"), ("description", "0-based page; default 0")])]),
    ("required", Json.arr #["handle"])])]

/-- The schema the model sees for `recall`. -/
def recallSchema : Json := Json.mkObj [("type", "function"), ("function", recallFunction)]

theorem recall_schema_name : schemaName recallSchema = "recall" := by
  have h1 : recallSchema.getObjVal? "function" = .ok recallFunction := mkObj_get _ ["type", "function"] rfl (by decide) (by simp)
  have h2 : recallFunction.getObjVal? "name" = .ok (Json.str "recall") :=
    mkObj_get _ ["name", "description", "parameters"] rfl (by decide) (by simp)
  simp [schemaName, h1, h2, Json.getStr?, Except.toOption, pure, Except.pure]

end LungSpec.ToolPorts
