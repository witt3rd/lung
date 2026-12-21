import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.Outcome
import LungSpec.PyStrike
import LungSpec.ReviewTool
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

/-! ### Generic tool-port orchestration (`ToolPortM`, `pythonPortM`, `finishPortM`, `reportPortM`, `recallPortM`, `dbQueryPortM`) -/

/-- A tool port parameterized over its effect monad `m`: name, schema, validity check, and runner. -/
structure ToolPortM (m : Type → Type) where
  name   : String
  schema : Json
  valid  : Json → Bool
  run    : String → m (Bool × String)

instance {m : Type → Type} [Applicative m] : Inhabited (ToolPortM m) :=
  ⟨{ name := "", schema := Json.null, valid := fun _ => false, run := fun _ => pure (false, "") }⟩

/-- Process output from invoking `psql` at the `db_query` boundary. -/
structure DbQueryOutput where
  exitCode : UInt32
  stdout   : String
  stderr   : String
  deriving DecidableEq, Repr

/-- Pure `psql` binary selection from `LUNG_POOL_PSQL` env value (defaults to `"psql"`). -/
def dbQueryPsqlBin (envVal : Option String) : String :=
  let s := (envVal.getD "psql").trimAscii.toString
  if s.isEmpty then "psql" else s

/-- Pure `db_query` process-output rendering: exit 0 yields `(true, stdout or "(0 rows)")`, non-zero yields `(false, stderr or exit-code message)`. -/
def dbQueryRenderOutput (out : DbQueryOutput) : Bool × String :=
  if out.exitCode == 0 then
    (true, if out.stdout.trimAscii.toString.isEmpty then "(0 rows)" else out.stdout)
  else
    let err := out.stderr.trimAscii.toString
    (false, if err.isEmpty then s!"db_query failed (exit {out.exitCode})" else err)

/-- Monadic orchestration of `pythonPort` over typed strike and stop-recording callbacks. -/
def pythonPortM {m : Type → Type} [Monad m]
    (pythonSchema : Json)
    (strike : String → m PyStrike.Reply)
    (roPaths : List String) (workdir : String)
    (recordStop : VbmWork.Outcome → m Unit) : ToolPortM m where
  name := "python"
  schema := pythonSchema
  valid := pyValid
  run args := do
    let r ← strike (pyCode args)
    match PyStrike.Reply.writeStop roPaths workdir r with
    | some o => recordStop o
    | none => pure ()
    pure (r.ok, r.render)

/-- Monadic orchestration of `finishPort` over a typed call-id reader. -/
def finishPortM {m : Type → Type} [Monad m]
    (getCallIds : m (List String)) : ToolPortM m where
  name := Outcome.finishName
  schema := Outcome.schema
  valid j := (Outcome.parse j).isSome
  run args := do
    let ids ← getCallIds
    pure (Outcome.finishRun ids args)

/-- Monadic orchestration of `reportPort` over `ReviewTool`. -/
def reportPortM {m : Type → Type} [Applicative m] : ToolPortM m where
  name := ReviewTool.reportName
  schema := ReviewTool.schema
  valid := fun _ => true
  run args := pure (ReviewTool.reportRun args)

/-- Monadic orchestration of `recallPort` over a typed store reader. -/
def recallPortM {m : Type → Type} [Monad m]
    (getStore : m (Array String)) : ToolPortM m where
  name := "recall"
  schema := recallSchema
  valid := recallValid
  run args := do
    let store ← getStore
    pure (readBack store (recallArgs args))

/-- Monadic orchestration of `dbQueryPort` over env-lookup and `psql` runner callbacks. -/
def dbQueryPortM {m : Type → Type} [Monad m]
    (getPsqlEnv : m (Option String))
    (runPsql : String → Array String → m DbQueryOutput) : ToolPortM m where
  name := "db_query"
  schema := dbQuerySchema
  valid := dbQueryValid
  run args := do
    let rawSql := dbQuerySql args
    if rawSql.isEmpty then return (false, "db_query: empty sql")
    let wrapped := wrapReadOnlySql rawSql
    let cmd := dbQueryPsqlBin (← getPsqlEnv)
    let out ← runPsql cmd #["-X", "-v", "ON_ERROR_STOP=1", "-P", "pager=off", "-c", wrapped]
    pure (dbQueryRenderOutput out)

/-! ### Theorems and witnesses for tool-port orchestration -/

theorem dbQueryPsqlBin_none :
    dbQueryPsqlBin none = if ("psql".trimAscii.toString).isEmpty then "psql" else "psql".trimAscii.toString := rfl

theorem dbQueryPsqlBin_empty (s : String) (h : s.trimAscii.isEmpty = true) :
    dbQueryPsqlBin (some s) = "psql" := by
  simp [dbQueryPsqlBin, h]

theorem dbQueryPsqlBin_custom (s : String) (h : s.trimAscii.isEmpty = false) :
    dbQueryPsqlBin (some s) = s.trimAscii.toString := by
  simp [dbQueryPsqlBin, h]

theorem dbQueryRenderOutput_ok_empty (out : DbQueryOutput)
    (hc : out.exitCode = 0) (hs : out.stdout.trimAscii.isEmpty = true) :
    dbQueryRenderOutput out = (true, "(0 rows)") := by
  simp [dbQueryRenderOutput, hc, hs]

theorem dbQueryRenderOutput_ok_rows (out : DbQueryOutput)
    (hc : out.exitCode = 0) (hs : out.stdout.trimAscii.isEmpty = false) :
    dbQueryRenderOutput out = (true, out.stdout) := by
  simp [dbQueryRenderOutput, hc, hs]

theorem dbQueryRenderOutput_err_with_stderr (out : DbQueryOutput)
    (hc : out.exitCode ≠ 0) (hs : out.stderr.trimAscii.isEmpty = false) :
    dbQueryRenderOutput out = (false, out.stderr.trimAscii.toString) := by
  simp [dbQueryRenderOutput, hc, hs]

theorem dbQueryRenderOutput_err_empty_stderr (out : DbQueryOutput)
    (hc : out.exitCode ≠ 0) (hs : out.stderr.trimAscii.isEmpty = true) :
    dbQueryRenderOutput out = (false, s!"db_query failed (exit {out.exitCode})") := by
  simp [dbQueryRenderOutput, hc, hs]

theorem dbQueryPortM_empty_sql_skips_runner {m : Type → Type} [Monad m]
    (getPsqlEnv : m (Option String))
    (runPsql1 runPsql2 : String → Array String → m DbQueryOutput)
    (args : String) (he : dbQuerySql args = "") :
    (dbQueryPortM getPsqlEnv runPsql1).run args = (dbQueryPortM getPsqlEnv runPsql2).run args := by
  simp [dbQueryPortM, he]

/-- Mission reconciliation §One common tool turn: nonempty SQL uses one runner
    action. Neither the result format nor an error schedules another attempt.
    This assumes the runner itself launches the client once. -/
theorem dbQueryPortM_run_once {m : Type → Type} [Monad m]
    (getClient : m (Option String)) (run : String → Array String → m DbQueryOutput)
    (args : String) (h : dbQuerySql args ≠ "") :
    (dbQueryPortM getClient run).run args = (do
      let cmd := dbQueryPsqlBin (← getClient)
      let out ← run cmd #["-X", "-v", "ON_ERROR_STOP=1", "-P", "pager=off", "-c", wrapReadOnlySql (dbQuerySql args)]
      pure (dbQueryRenderOutput out)) := by
  simp [dbQueryPortM, String.isEmpty_iff, h]

#guard dbQuerySql "{\"sql\":\"select 1\"}" == "select 1"

theorem recallPortM_run_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (store : Array String) (args : String) :
    (recallPortM (m := m) (pure store)).run args = pure (readBack store (recallArgs args)) := by
  simp [recallPortM]

theorem finishPortM_run_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (ids : List String) (args : String) :
    (finishPortM (m := m) (pure ids)).run args = pure (Outcome.finishRun ids args) := by
  simp [finishPortM]

theorem reportPortM_run_eq {m : Type → Type} [Applicative m] (args : String) :
    (reportPortM (m := m)).run args = pure (ReviewTool.reportRun args) := rfl

theorem pythonPortM_no_writeStop {m : Type → Type} [Monad m] [LawfulMonad m]
    (schema : Json) (strike : String → m PyStrike.Reply)
    (roPaths : List String) (workdir : String)
    (rec1 rec2 : VbmWork.Outcome → m Unit)
    (r : PyStrike.Reply) (args : String)
    (hs : strike (pyCode args) = pure r)
    (hnone : PyStrike.Reply.writeStop roPaths workdir r = none) :
    (pythonPortM schema strike roPaths workdir rec1).run args =
      (pythonPortM schema strike roPaths workdir rec2).run args := by
  simp [pythonPortM, hs, hnone]

/-! ### Hook-bundle wiring for `Lung.Ports` (`ToolPortHooks`, `mkToolPortHooks`, `*H`) -/

/-- Effect callbacks required to assemble `pythonPort`, `finishPort`, `reportPort`, `recallPort`, and `dbQueryPort` without wrapper lambdas in `impl/`. -/
structure ToolPortHooks (m : Type → Type) (Sandbox StopRef CallRef StoreRef : Type) where
  pythonSchema : Json
  strike       : Sandbox → String → m PyStrike.Reply
  roPaths      : Sandbox → List String
  workdir      : Sandbox → String
  recordStop   : StopRef → VbmWork.Outcome → m Unit
  getCallIds   : CallRef → m (List String)
  getStore     : StoreRef → m (Array String)
  getPsqlEnv   : m (Option String)
  runPsql      : String → Array String → m DbQueryOutput

/-- Assemble `ToolPortHooks` from concrete `IO`/`ST.Ref`/`IO.Process` primitives, keeping `or`/`some`, `map (·.id)`, `toString`, and `IO.Process.Output` unpacking in spec. -/
def mkToolPortHooks {m base : Type → Type} [Functor m] [MonadLiftT base m]
    {Sandbox StopRef Call CallRef StoreRef Path : Type}
    (pythonTools : Json)
    (strike : Sandbox → String → m PyStrike.Reply)
    (sandboxProtect : Sandbox → Array Path)
    (pathToString : Path → String)
    (sandboxWorkdir : Sandbox → Path)
    (modifyStop : StopRef → (Option VbmWork.Outcome → Option VbmWork.Outcome) → m Unit)
    (getCalls : CallRef → m (Array Call))
    (callId : Call → String)
    (getStore : StoreRef → m (Array String))
    (getEnv : String → base (Option String))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output) :
    ToolPortHooks m Sandbox StopRef CallRef StoreRef where
  pythonSchema := firstDeclared pythonTools
  strike := strike
  roPaths := fun sb => (sandboxProtect sb).toList.map pathToString
  workdir := fun sb => pathToString (sandboxWorkdir sb)
  recordStop := fun stop out => modifyStop stop (·.or (some out))
  getCallIds := fun calls => (fun xs => xs.toList.map callId) <$> getCalls calls
  getStore := getStore
  getPsqlEnv := liftM (getEnv "LUNG_POOL_PSQL")
  runPsql := fun cmd args =>
    (fun out => { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr }) <$>
      runProcess { cmd, args }

/-- Hook-bundled `pythonPort`. -/
def pythonPortH {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (sb : Sandbox) (stop : StopRef) : ToolPortM m :=
  pythonPortM h.pythonSchema (h.strike sb) (h.roPaths sb) (h.workdir sb) (h.recordStop stop)

/-- Hook-bundled `finishPort`. -/
def finishPortH {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (calls : CallRef) : ToolPortM m :=
  finishPortM (h.getCallIds calls)

/-- Hook-bundled `reportPort`. -/
def reportPortH {m : Type → Type} [Applicative m] {Sandbox StopRef CallRef StoreRef : Type}
    (_h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) : ToolPortM m :=
  reportPortM

/-- Hook-bundled `recallPort`. -/
def recallPortH {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (store : StoreRef) : ToolPortM m :=
  recallPortM (h.getStore store)

/-- Hook-bundled `dbQueryPort`. -/
def dbQueryPortH {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) : ToolPortM m :=
  dbQueryPortM h.getPsqlEnv h.runPsql

/-! ### Hook-bundle theorems and non-vacuity witnesses (`ToolPortHooks`) -/

theorem pythonPortH_name {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) (sb : Sandbox) (stop : StopRef) :
    (pythonPortH h sb stop).name = "python" := rfl

theorem finishPortH_name {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) (calls : CallRef) :
    (finishPortH h calls).name = Outcome.finishName := rfl

theorem reportPortH_name {m : Type → Type} [Applicative m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) :
    (reportPortH h).name = ReviewTool.reportName := rfl

theorem recallPortH_name {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) (store : StoreRef) :
    (recallPortH h store).name = "recall" := rfl

theorem dbQueryPortH_name {m : Type → Type} [Monad m] {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) :
    (dbQueryPortH h).name = "db_query" := rfl

theorem mkToolPortHooks_adapters {m base : Type → Type} [Functor m] [MonadLiftT base m]
    {Sandbox StopRef Call CallRef StoreRef Path : Type}
    (pythonTools : Json)
    (strike : Sandbox → String → m PyStrike.Reply)
    (sandboxProtect : Sandbox → Array Path)
    (pathToString : Path → String)
    (sandboxWorkdir : Sandbox → Path)
    (modifyStop : StopRef → (Option VbmWork.Outcome → Option VbmWork.Outcome) → m Unit)
    (getCalls : CallRef → m (Array Call))
    (callId : Call → String)
    (getStore : StoreRef → m (Array String))
    (getEnv : String → base (Option String))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (sb : Sandbox) (stop : StopRef) (out : VbmWork.Outcome) :
    let h := mkToolPortHooks (m := m) (base := base) pythonTools strike sandboxProtect pathToString sandboxWorkdir
      modifyStop getCalls callId getStore getEnv runProcess
    h.pythonSchema = firstDeclared pythonTools ∧
    h.roPaths sb = (sandboxProtect sb).toList.map pathToString ∧
    h.workdir sb = pathToString (sandboxWorkdir sb) ∧
    h.recordStop stop out = modifyStop stop (·.or (some out)) ∧
    h.getPsqlEnv = liftM (getEnv "LUNG_POOL_PSQL") :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pythonPortH_no_writeStop {m : Type → Type} [Monad m] [LawfulMonad m]
    {Sandbox StopRef CallRef StoreRef : Type}
    (h1 h2 : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (hsch : h1.pythonSchema = h2.pythonSchema)
    (hstr : h1.strike = h2.strike)
    (hro : h1.roPaths = h2.roPaths)
    (hwd : h1.workdir = h2.workdir)
    (sb : Sandbox) (stop1 stop2 : StopRef)
    (r : PyStrike.Reply) (args : String)
    (hs : h1.strike sb (pyCode args) = pure r)
    (hnone : PyStrike.Reply.writeStop (h1.roPaths sb) (h1.workdir sb) r = none) :
    (pythonPortH h1 sb stop1).run args = (pythonPortH h2 sb stop2).run args := by
  have hs2 : h2.strike sb (pyCode args) = pure r := hstr ▸ hs
  have hnone2 : PyStrike.Reply.writeStop (h2.roPaths sb) (h2.workdir sb) r = none := by
    simpa [hro, hwd] using hnone
  simp [pythonPortH, pythonPortM, hsch, hs, hs2, hnone, hnone2]

theorem finishPortH_run_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (calls : CallRef) (ids : List String) (args : String)
    (hids : h.getCallIds calls = pure ids) :
    (finishPortH h calls).run args = pure (Outcome.finishRun ids args) := by
  simp [finishPortH, finishPortM, hids]

theorem reportPortH_run_eq {m : Type → Type} [Applicative m]
    {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef) (args : String) :
    (reportPortH h).run args = pure (ReviewTool.reportRun args) := rfl

theorem recallPortH_run_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    {Sandbox StopRef CallRef StoreRef : Type}
    (h : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (store : StoreRef) (texts : Array String) (args : String)
    (hst : h.getStore store = pure texts) :
    (recallPortH h store).run args = pure (readBack texts (recallArgs args)) := by
  simp [recallPortH, recallPortM, hst]

theorem dbQueryPortH_empty_sql_skips_runner {m : Type → Type} [Monad m]
    {Sandbox StopRef CallRef StoreRef : Type}
    (h1 h2 : ToolPortHooks m Sandbox StopRef CallRef StoreRef)
    (args : String) (he : dbQuerySql args = "") :
    (dbQueryPortH h1).run args = (dbQueryPortH h2).run args := by
  simp [dbQueryPortH, dbQueryPortM, he]

/-- Non-vacuity witness: `dbQuerySql` on non-JSON input returns `""` (empty-SQL short-circuit without touching `runPsql`). -/
example (h : Json.parse "not-json" = .error "unexpected end of input") : dbQuerySql "not-json" = "" := by
  simp [dbQuerySql, h]

/-- Non-vacuity witness: `dbQueryRenderOutput` on a non-zero exit with empty stderr returns `"db_query failed (exit 2)"`. -/
example (h : ("" : String).trimAscii.isEmpty = true) :
    dbQueryRenderOutput { exitCode := 2, stdout := "", stderr := "" } = (false, "db_query failed (exit 2)") :=
  dbQueryRenderOutput_err_empty_stderr _ (by decide) h

#guard dbQuerySql "{}" == ""
#guard dbQueryPsqlBin none == "psql"
#guard dbQueryPsqlBin (some "   ") == "psql"
#guard dbQueryPsqlBin (some " /usr/bin/psql ") == "/usr/bin/psql"
#guard dbQueryRenderOutput { exitCode := 0, stdout := "  \n", stderr := "" } == (true, "(0 rows)")
#guard dbQueryRenderOutput { exitCode := 0, stdout := "1\n", stderr := "" } == (true, "1\n")
#guard dbQueryRenderOutput { exitCode := 1, stdout := "", stderr := "permission denied\n" } == (false, "permission denied")
#guard dbQueryRenderOutput { exitCode := 2, stdout := "", stderr := "" } == (false, "db_query failed (exit 2)")

/-- Non-vacuity witness: `pythonPortM` on a clean `PyStrike.Reply` has `writeStop = none`. -/
example : PyStrike.Reply.writeStop ["/etc"] "/tmp/work"
    { ok := true, value := .null, stdout := "ok", stderr := "", error := none } = none := by
  decide +kernel

private def sampleToolPortHooks (psqlEnv : Option String := none) (psqlOut : IO.Process.Output := { exitCode := 0, stdout := "1\n", stderr := "" }) :
    ToolPortHooks Id Unit Unit (List String) (Array String) :=
  mkToolPortHooks (m := Id) (base := Id)
    (Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "python")])]])
    (fun _ _ => { ok := true, value := .null, stdout := "ok", stderr := "", error := none })
    (fun _ => #[])
    (fun s => s)
    (fun _ => "/tmp/work")
    (fun _ _ => ())
    (fun ids => ids.toArray)
    (fun s => s)
    (fun store => store)
    (fun _ => psqlEnv)
    (fun _ => psqlOut)

#guard (pythonPortH (sampleToolPortHooks) () ()).name == "python"
#guard (finishPortH (sampleToolPortHooks) ["c1"]).name == Outcome.finishName
#guard (reportPortH (sampleToolPortHooks)).name == ReviewTool.reportName
#guard Id.run ((recallPortH (sampleToolPortHooks) #["hello"]).run "{\"handle\":0}") == (true, "hello")
#guard Id.run ((dbQueryPortH (sampleToolPortHooks)).run "{}") == (false, "db_query: empty sql")
#guard Id.run ((dbQueryPortH (sampleToolPortHooks (some "/usr/bin/psql"))).run "{\"sql\":\"SELECT 1\"}") == (true, "1\n")

/-- Concrete `IO` binding of `ToolPortHooks` over `PyStrike.Sandbox IO Child IO.Ref`, `IO.Ref`, `ST.Ref`, `IO.getEnv`, and `IO.Process.output`. -/
def ioToolPortHooks {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (pythonTools : Json)
    (strike : PyStrike.Sandbox IO Child IO.Ref → String → IO PyStrike.Reply)
    (callId : Call → String) :
    ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)) :=
  mkToolPortHooks
    pythonTools
    strike
    (fun sb => sb.cfg.protect)
    System.FilePath.toString
    (fun sb => sb.cfg.workdir)
    ST.Ref.modify
    ST.Ref.get
    callId
    ST.Ref.get
    IO.getEnv
    IO.Process.output

/-- `IO` `pythonPort` using `ioToolPortHooks`. -/
def ioPythonPort {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (sb : PyStrike.Sandbox IO Child IO.Ref) (stop : IO.Ref (Option VbmWork.Outcome)) : ToolPortM IO :=
  pythonPortH h sb stop

/-- `IO` `finishPort` using `ioToolPortHooks`. -/
def ioFinishPort {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (calls : IO.Ref (Array Call)) : ToolPortM IO :=
  finishPortH h calls

/-- `IO` `reportPort` using `ioToolPortHooks`. -/
def ioReportPort {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) : ToolPortM IO :=
  reportPortH h

/-- `IO` `recallPort` using `ioToolPortHooks`. -/
def ioRecallPort {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (store : IO.Ref (Array String)) : ToolPortM IO :=
  recallPortH h store

/-- `IO` `dbQueryPort` using `ioToolPortHooks`. -/
def ioDbQueryPort {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) : ToolPortM IO :=
  dbQueryPortH h

/-! ### Theorems and non-vacuity witnesses for `ioToolPortHooks` and `io*Port` -/

theorem ioToolPortHooks_pythonSchema {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (pythonTools : Json)
    (strike : PyStrike.Sandbox IO Child IO.Ref → String → IO PyStrike.Reply)
    (callId : Call → String) :
    (ioToolPortHooks pythonTools strike callId).pythonSchema = firstDeclared pythonTools := rfl

theorem ioToolPortHooks_roPaths {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (pythonTools : Json)
    (strike : PyStrike.Sandbox IO Child IO.Ref → String → IO PyStrike.Reply)
    (callId : Call → String)
    (sb : PyStrike.Sandbox IO Child IO.Ref) :
    (ioToolPortHooks pythonTools strike callId).roPaths sb =
      sb.cfg.protect.toList.map System.FilePath.toString := rfl

theorem ioToolPortHooks_workdir {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (pythonTools : Json)
    (strike : PyStrike.Sandbox IO Child IO.Ref → String → IO PyStrike.Reply)
    (callId : Call → String)
    (sb : PyStrike.Sandbox IO Child IO.Ref) :
    (ioToolPortHooks pythonTools strike callId).workdir sb = sb.cfg.workdir.toString := rfl

theorem ioToolPortHooks_getPsqlEnv {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (pythonTools : Json)
    (strike : PyStrike.Sandbox IO Child IO.Ref → String → IO PyStrike.Reply)
    (callId : Call → String) :
    (ioToolPortHooks pythonTools strike callId).getPsqlEnv =
      (IO.getEnv "LUNG_POOL_PSQL" : IO (Option String)) := rfl

theorem ioPythonPort_eq {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (sb : PyStrike.Sandbox IO Child IO.Ref) (stop : IO.Ref (Option VbmWork.Outcome)) :
    ioPythonPort h sb stop = pythonPortH h sb stop := rfl

theorem ioFinishPort_eq {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (calls : IO.Ref (Array Call)) :
    ioFinishPort h calls = finishPortH h calls := rfl

theorem ioReportPort_eq {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) :
    ioReportPort h = reportPortH h := rfl

theorem ioRecallPort_eq {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (store : IO.Ref (Array String)) :
    ioRecallPort h store = recallPortH h store := rfl

theorem ioDbQueryPort_eq {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) :
    ioDbQueryPort h = dbQueryPortH h := rfl

theorem ioPythonPort_name {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (sb : PyStrike.Sandbox IO Child IO.Ref) (stop : IO.Ref (Option VbmWork.Outcome)) :
    (ioPythonPort h sb stop).name = "python" := rfl

theorem ioFinishPort_name {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (calls : IO.Ref (Array Call)) :
    (ioFinishPort h calls).name = Outcome.finishName := rfl

theorem ioReportPort_name {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) :
    (ioReportPort h).name = ReviewTool.reportName := rfl

theorem ioRecallPort_name {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String)))
    (store : IO.Ref (Array String)) :
    (ioRecallPort h store).name = "recall" := rfl

theorem ioDbQueryPort_name {Child : IO.Process.StdioConfig → Type} {Call : Type}
    (h : ToolPortHooks IO (PyStrike.Sandbox IO Child IO.Ref) (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Call)) (IO.Ref (Array String))) :
    (ioDbQueryPort h).name = "db_query" := rfl

/-- Non-vacuity witness: `ioToolPortHooks` preserves `firstDeclared` and names on concrete `IO` ports. -/
example :
    let h : ToolPortHooks IO (PyStrike.Sandbox IO (fun _ => Unit) IO.Ref) (IO.Ref (Option VbmWork.Outcome))
        (IO.Ref (Array String)) (IO.Ref (Array String)) :=
      ioToolPortHooks
        (Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "python")])]])
        (fun _ _ => pure { ok := true, value := .null, stdout := "ok", stderr := "", error := none })
        (fun s => s)
    h.pythonSchema = Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "python")])] ∧
    (ioReportPort h).name = ReviewTool.reportName ∧
    (ioDbQueryPort h).name = "db_query" := by
  exact ⟨rfl, rfl, rfl⟩

end LungSpec.ToolPorts
