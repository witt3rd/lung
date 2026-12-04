import LeanJson.Compat
import LungSpec.JsonRead
/-! # The tool ports' words: what a port's arguments say, what `recall` answers and what a verb port logs, as functions (glue F2b)

A tool is a port (decision 0007 section 11): a name, the schema the model sees, a cheap check that the arguments fit, and a runner. `Lung.Ports` built the three ports and decided, in I/O code, what each
one reads from the arguments the model sent, which stored text `recall` returns and in what words it refuses, and what a verb port says on stderr (2,000-odd expression nodes). Here each is a
function. The handler holds the store, runs the Python in the jail or calls the fleet and the chief, and says what it is given.

* **`recall` serves the whole stored text, and only that** (`readBack_ok_iff`, `readBack_unknown`): a handle names a stored text or it does not; the answer is `true` exactly when it does, and a refusal names the handle it
  did not find. The answer is the stored text itself, un-paged (`readBack_text`): what is shown of a long text in the context is bounded by admission, not by `recall`.
* **What the arguments say is read the same way everywhere** (`recallArgs`, `recallValid`, `pyCode`, `pyValid`): the handle is a natural number (a missing handle 0, which is a stored text or not), the code is a string; the
  machine refuses a call whose arguments do not fit before it runs (`recallValid_of`, `pyValid_of`, `pyValid_missing`), and an argument text that is not JSON reads as no arguments (`pyCode_bad_json`).
* **A function's name is the one its schema declares** (`schemaName`, `recall_schema_name`): the names a verb set declares, in order (`portNames`).
* **A verb's line on stderr names its set, the verb and the first 110 characters of what it answered** (`verbLog`).

What is **not** proved: that the model's arguments fit the schema (the machine refuses what does not, `valid`), that the Python ran in the jail, that the fleet's verb did what it answered (`Lung.Fleet`, `Lung.Chief`).
`impl/Lung/ToolPortsCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.ToolPorts
open LeanJson.Compat LungSpec
open LungSpec (jstr jnat jreq)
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

/-- What `recall` is asked: the handle (0 when it is missing or not a number; arguments that are not JSON read as an object with nothing in it). -/
def recallArgs (args : String) : Nat :=
  jnat ((Json.parse args).toOption.getD Json.null) "handle"

/-- Do the arguments fit: the handle is a natural number. -/
def recallValid (j : Json) : Bool := (jreq j "handle").isSome

theorem recallValid_of (j : Json) (n : Nat) (h : j.getObjVal? "handle" = .ok (n : Json)) : recallValid j = true := by
  simp [recallValid, jreq_of h]

theorem recallArgs_of (args : String) (j : Json) (n : Nat) (hp : Json.parse args = .ok j) (h : j.getObjVal? "handle" = .ok (n : Json)) :
    recallArgs args = n := by
  simp only [recallArgs, hp, Except.toOption, Option.getD_some, jnat_of h]

/-! ### `recall` -/

/-- What `recall` answers (`readBack`) for a handle into the stored texts: whether it served, and the text for the model. The whole stored text, not a page of it: what the model is shown of a long text in its context is bounded at admission. -/
def readBack (store : Array String) (h : Nat) : Bool × String :=
  match store[h]? with
  | none => (false, s!"[recall: there is no stored text with handle {h}]")
  | some t => (true, t)

theorem readBack_unknown (store : Array String) (h : Nat) (hn : store[h]? = none) :
    readBack store h = (false, s!"[recall: there is no stored text with handle {h}]") := by simp [readBack, hn]

/-- **A stored text is served exactly when its handle exists.** -/
theorem readBack_ok_iff (store : Array String) (h : Nat) : (readBack store h).1 = true ↔ ∃ t, store[h]? = some t := by
  unfold readBack
  cases hs : store[h]? with
  | none => simp
  | some t => simp

/-- **The answer is the stored text, whole.** -/
theorem readBack_text (store : Array String) (h : Nat) (t : String) (hs : store[h]? = some t) : (readBack store h).2 = t := by
  simp only [readBack, hs]

/-- The declaration of `recall`, as the provider takes it. -/
def recallFunction : Json := Json.mkObj [
  ("name", "recall"),
  ("description", "Read back the full text of a message that was elided from your context (the marker names its handle). Returns the whole stored text."),
  ("parameters", Json.mkObj [("type", "object"),
    ("properties", Json.mkObj [("handle", Json.mkObj [("type", "integer"), ("description", "The handle named in the elision marker")])]),
    ("required", Json.arr #["handle"])])]

/-- The schema the model sees for `recall`. -/
def recallSchema : Json := Json.mkObj [("type", "function"), ("function", recallFunction)]

theorem recall_schema_name : schemaName recallSchema = "recall" := by
  have h1 : recallSchema.getObjVal? "function" = .ok recallFunction := mkObj_get _ ["type", "function"] rfl (by decide) (by simp)
  have h2 : recallFunction.getObjVal? "name" = .ok (Json.str "recall") :=
    mkObj_get _ ["name", "description", "parameters"] rfl (by decide) (by simp)
  simp [schemaName, h1, h2, Json.getStr?, Except.toOption, pure, Except.pure]


/-! ### Harness-mediated read-only Postgres query (`db_query`, enabled when `LUNG_DB_QUERY=1`) -/

/-- Whether the harness-mediated `db_query` tool is enabled by environment (`LUNG_DB_QUERY=1`). -/
def dbQueryEnabled (v : Option String) : Bool :=
  match v with
  | some "1" => true
  | some "true" => true
  | _ => false

/-- The provider function declaration of `db_query`: read-only SQL against the project's Postgres pool database. -/
def dbQuerySchema : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [
    ("name", "db_query"),
    ("description", "Run a read-only SQL query against the project's Postgres database (lung.* and pgmq.* tables) inside a READ ONLY transaction with a 10s statement timeout. Use this to inspect live queue state, active leases, items, initiatives, goals, outcomes, asks, incidents, hosts, and steward reports."),
    ("parameters", Json.mkObj [
      ("type", "object"),
      ("properties", Json.mkObj [
        ("sql", Json.mkObj [("type", "string"), ("description", "A single read-only SQL SELECT/WITH query.")])
      ]),
      ("required", Json.arr #["sql"])
    ])
  ])]

/-- The SQL string of a `db_query` call; non-JSON or missing `sql` reads as empty. -/
def dbQuerySql (args : String) : String :=
  match Json.parse args with
  | .ok j => (jstr j "sql").trimAscii.toString
  | .error _ => ""

/-- Do the arguments fit `db_query`: non-empty string under `sql`. -/
def dbQueryValid (j : Json) : Bool :=
  match (j.getObjVal? "sql").toOption.bind (·.getStr?.toOption) with
  | some s => !s.trimAscii.toString.isEmpty
  | none => false

/-- Wrap a SQL query inside a strict `READ ONLY` transaction with a 10s timeout. -/
def wrapReadOnlySql (sql : String) : String :=
  let cleaned := sql.trimAscii.toString
  let stripped := if cleaned.endsWith ";" then (cleaned.dropEnd 1).toString else cleaned
  "BEGIN TRANSACTION READ ONLY;
SET LOCAL statement_timeout = '10s';
" ++ stripped ++ ";
COMMIT;"

theorem dbQuery_schema_name : schemaName dbQuerySchema = "db_query" := by decide

theorem dbQueryValid_of (j : Json) (s : String) (h : j.getObjVal? "sql" = .ok (Json.str s))
    (hne : s.trimAscii.isEmpty = false) : dbQueryValid j = true := by
  simp [dbQueryValid, h, Json.getStr?, Except.toOption, pure, Except.pure, Option.bind, hne]

theorem dbQueryEnabled_off : dbQueryEnabled none = false ∧ dbQueryEnabled (some "0") = false := by decide
theorem dbQueryEnabled_on : dbQueryEnabled (some "1") = true := by decide

end LungSpec.ToolPorts
