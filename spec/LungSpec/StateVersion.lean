/-! # LungSpec.StateVersion: compiled-in `StatePort.schemaVersion` and transaction-local `search_path` (decision 0082, **unwired**)

Pure specification of the binary's compiled-in schema version contract (`schemaVersion : String`, data rather than a feature flag)
and the validated transaction-local `search_path` helper (`SELECT set_config('search_path', '<versioned_schema>, public', true)`).
Invalid or empty schema names fail closed.
Generic: no project, host, person, or vendor is named. -/
namespace LungSpec.StateVersion

/-- Compiled-in schema version contract for `StatePort` (data, not a feature flag). -/
def schemaVersion : String := "lung_0001_plan_init"

/-- Typed port contract carrying the binary's compiled-in schema version. -/
structure StatePort where
  schemaVersion : String := schemaVersion
  deriving DecidableEq, Repr

/-- Typed refusals when constructing a transaction-local `search_path` statement. -/
inductive Refusal where
  | emptySchema
  | invalidSchema (name : String)
  deriving DecidableEq, Repr

/-- ASCII letter or underscore: legal start of an unquoted Postgres identifier. -/
def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- ASCII letter, digit, or underscore: legal character of an unquoted Postgres identifier. -/
def isIdentChar (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

/-- A safe, non-empty Postgres schema identifier (unquoted `[A-Za-z_][A-Za-z0-9_]*`, length ≤ 63). -/
def validSchemaName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentChar && s.length ≤ 63

/-- Build the transaction-local `set_config` statement for `StatePort`, failing closed on empty or invalid names. -/
def searchPathSql (schema : String) : Except Refusal String :=
  if schema.isEmpty then .error .emptySchema
  else if validSchemaName schema = false then .error (.invalidSchema schema)
  else .ok s!"SELECT set_config('search_path', '{schema}, public', true)"

/-- Human-readable refusal message for `Refusal`. -/
def Refusal.message : Refusal → String
  | .emptySchema => "empty StatePort.schemaVersion"
  | .invalidSchema name => s!"invalid StatePort.schemaVersion: {name}"

/-- Prepend transaction-local `set_config('search_path', ...)` to `query` when `schema?` is `some sv`, failing closed on empty or invalid schema names. -/
def withSearchPath (schema? : Option String) (query : String) : Except String String :=
  match schema? with
  | none => .ok query
  | some sv =>
    match searchPathSql sv with
    | .ok stmt => .ok (stmt ++ ";\n" ++ query)
    | .error r => .error r.message

/-! ## Theorems -/

private theorem isIdentChar_of_start {c : Char} (h : isIdentStart c = true) : isIdentChar c = true := by
  simp [isIdentChar, h]

/-- Every character in a valid schema name satisfies `isIdentChar`. -/
theorem validSchemaName_safe_chars (s : String) (h : validSchemaName s = true) :
    ∀ c ∈ s.toList, isIdentChar c = true := by
  unfold validSchemaName at h
  cases hl : s.toList with
  | nil => rw [hl] at h; simp at h
  | cons c rest =>
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact isIdentChar_of_start h.1.1
    · exact List.all_eq_true.1 h.1.2 x hx

/-- A valid schema name contains no SQL-breaking characters (`'`, `;`, `,`, `\`, or space). -/
theorem validSchemaName_no_sql_meta (s : String) (h : validSchemaName s = true) :
    '\'' ∉ s.toList ∧ ';' ∉ s.toList ∧ ',' ∉ s.toList ∧ '\\' ∉ s.toList ∧ ' ' ∉ s.toList := by
  have hsafe := validSchemaName_safe_chars s h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hm <;> have := hsafe _ hm <;> revert this <;> decide

/-- A valid schema name is non-empty and within Postgres's 63-byte identifier limit. -/
theorem validSchemaName_nonempty_bounded (s : String) (h : validSchemaName s = true) :
    s.isEmpty = false ∧ s.length ≤ 63 := by
  unfold validSchemaName at h
  cases hl : s.toList with
  | nil => rw [hl] at h; simp at h
  | cons c rest =>
    rw [hl] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, h.2⟩
    cases he : s.isEmpty
    · rfl
    · have hnil : s.toList = [] := by simpa using he
      rw [hnil] at hl; cases hl

/-- Any valid schema name produces the exact transaction-local `set_config` statement. -/
theorem searchPathSql_ok (s : String) (h : validSchemaName s = true) :
    searchPathSql s = .ok s!"SELECT set_config('search_path', '{s}, public', true)" := by
  have ⟨hne, _⟩ := validSchemaName_nonempty_bounded s h
  simp [searchPathSql, hne, h]

/-- An empty schema name fails closed with `emptySchema`. -/
theorem searchPathSql_empty_refused : searchPathSql "" = .error .emptySchema := by
  rfl

/-- Any non-empty invalid schema name fails closed with `invalidSchema`. -/
theorem searchPathSql_invalid_refused (s : String) (hne : s.isEmpty = false) (h : validSchemaName s = false) :
    searchPathSql s = .error (.invalidSchema s) := by
  simp [searchPathSql, hne, h]

/-- `searchPathSql` succeeds only for valid schema names (fail-closed soundness). -/
theorem searchPathSql_fail_closed (s sql : String) (h : searchPathSql s = .ok sql) :
    validSchemaName s = true := by
  unfold searchPathSql at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hne hbad
      cases hv : validSchemaName s
      · exact absurd hv hbad
      · rfl

/-- The compiled-in `schemaVersion` is valid and produces a well-formed `set_config` statement. -/
theorem schemaVersion_valid :
    validSchemaName schemaVersion = true ∧
    searchPathSql schemaVersion = .ok "SELECT set_config('search_path', 'lung_0001_plan_init, public', true)" :=
  ⟨by decide, rfl⟩

/-- Without a configured schema version, `withSearchPath` leaves the query unchanged. -/
theorem withSearchPath_none (query : String) :
    withSearchPath none query = .ok query :=
  rfl

/-- With a valid schema version, `withSearchPath` prepends the transaction-local `set_config` statement. -/
theorem withSearchPath_some_valid (sv query : String) (h : validSchemaName sv = true) :
    withSearchPath (some sv) query =
      .ok (s!"SELECT set_config('search_path', '{sv}, public', true)" ++ ";\n" ++ query) := by
  simp [withSearchPath, searchPathSql_ok sv h]

/-- An empty schema version fails closed in `withSearchPath`. -/
theorem withSearchPath_some_empty (query : String) :
    withSearchPath (some "") query = .error "empty StatePort.schemaVersion" :=
  rfl

/-- A non-empty invalid schema version fails closed in `withSearchPath`. -/
theorem withSearchPath_some_invalid (sv query : String) (hne : sv.isEmpty = false) (h : validSchemaName sv = false) :
    withSearchPath (some sv) query = .error s!"invalid StatePort.schemaVersion: {sv}" := by
  simp [withSearchPath, searchPathSql_invalid_refused sv hne h, Refusal.message]

/-- `withSearchPath (some sv) query` succeeds only for valid schema names (fail-closed soundness). -/
theorem withSearchPath_fail_closed (sv query out : String) (h : withSearchPath (some sv) query = .ok out) :
    validSchemaName sv = true := by
  dsimp [withSearchPath] at h
  cases hs : searchPathSql sv with
  | ok stmt => exact searchPathSql_fail_closed sv stmt hs
  | error r => rw [hs] at h; cases h

/-! ## Non-vacuity witnesses -/

example : validSchemaName "lung_0001_plan_init" = true := by decide
example : searchPathSql "lung_0001_plan_init" =
    .ok "SELECT set_config('search_path', 'lung_0001_plan_init, public', true)" := by rfl
example : searchPathSql "" = .error .emptySchema := by rfl
example : searchPathSql "x'; DROP TABLE goals;--" = .error (.invalidSchema "x'; DROP TABLE goals;--") := by rfl
example : searchPathSql "0001_init" = .error (.invalidSchema "0001_init") := by rfl
example : searchPathSql "lung 0001" = .error (.invalidSchema "lung 0001") := by rfl
example : (StatePort.mk schemaVersion).schemaVersion = "lung_0001_plan_init" := rfl
example : withSearchPath none "select 1" = .ok "select 1" := rfl
example : withSearchPath (some schemaVersion) "select 1" =
    .ok "SELECT set_config('search_path', 'lung_0001_plan_init, public', true);\nselect 1" := rfl
example : withSearchPath (some "") "select 1" = .error "empty StatePort.schemaVersion" := rfl
example : withSearchPath (some "bad'; drop table goals;--") "select 1" =
    .error "invalid StatePort.schemaVersion: bad'; drop table goals;--" := rfl

end LungSpec.StateVersion
