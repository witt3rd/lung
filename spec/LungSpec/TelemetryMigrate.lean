/-! # LungSpec.TelemetryMigrate: the pure plan of the telemetry store's migrations (decision 0070; UNWIRED)

The telemetry store's schema (`docs/telemetry/clickhouse.sql`, migration 0001, idempotent) changes over time as an ORDERED LIST of migrations, each a number and the hash of its content. The store records which are applied (number, hash). `plan files applied` is the whole decision of the migrate command, as a pure function of those two lists: it returns the migrations still to apply, in order, or REFUSES with a typed reason that names the number.

Specified here, nothing else: no I/O, no JSON, no hashing (a hash is carried text, compared for equality), no wiring (nothing imports this module; the command that reads the files and talks to the store is a later item). There is NO number of ours: the first migration's number is whatever the files say, and the only arithmetic is "the next number is the successor".

## The rule

1. The FILES must be a chain: each number is the successor of the one before (`checkChain`). The same number twice is `duplicate`; any other step is a `gap`.
2. The APPLIED list must be a PREFIX of the files, hash for hash (`matchApplied`): at the first place they differ, an applied migration whose number the files have in that place but whose hash differs is `mismatch`; an applied number the files no longer have is `missingFile`; an applied number the files have, but not there (a migration skipped before it), is `outOfOrder`.
3. What is left of the files after the prefix is the plan.

## What is proved

`plan_ok_iff`: `plan files applied = ok r` exactly when the files are a chain and `files = applied ++ r` (the plan IS the unapplied suffix). `plan_suffix`: the plan never reorders (it is a suffix of the files). `plan_idempotent`: after applying a plan, planning again gives the empty plan. `plan_ok_mono`: planning is stable one migration at a time. Each refusal has a witness (`example`s below) and a theorem says when it is given (`plan_mismatch`, `plan_missingFile`, `plan_duplicate`, `plan_gap`); `good_*` examples are accepted (non-vacuity of every conditional theorem).
-/

namespace LungSpec.TelemetryMigrate

/-- A migration: its number and the hash of its content (carried text, compared for equality). The store records an applied one in the same shape. -/
structure Migration where
  number : Nat
  hash : String
  deriving DecidableEq, Repr

/-- Why a plan is refused; each names the number it is about. -/
inductive Refusal where
  /-- The files jump from `after` to `number` (not its successor). -/
  | gap (after number : Nat)
  /-- Two consecutive files carry the same number. -/
  | duplicate (number : Nat)
  /-- An applied migration whose recorded hash differs from the file's. -/
  | mismatch (number : Nat) (recorded file : String)
  /-- An applied number the files no longer have. -/
  | missingFile (number : Nat)
  /-- An applied number the files have, but not in its place: an earlier file was never applied. -/
  | outOfOrder (number : Nat)
  deriving DecidableEq, Repr

/-- The files form a chain: every number is the successor of the one before. `prev` is the number before. -/
def checkChain : Option Nat → List Migration → Except Refusal Unit
  | _, [] => .ok ()
  | none, m :: ms => checkChain (some m.number) ms
  | some p, m :: ms =>
    if m.number = p then .error (.duplicate m.number)
    else if m.number = p + 1 then checkChain (some m.number) ms
    else .error (.gap p m.number)

/-- The applied list must be a prefix of the files; what is left of the files is the answer. -/
def matchApplied : List Migration → List Migration → Except Refusal (List Migration)
  | fs, [] => .ok fs
  | [], a :: _ => .error (.missingFile a.number)
  | f :: fs, a :: as =>
    if f.number = a.number then
      if f.hash = a.hash then matchApplied fs as
      else .error (.mismatch a.number a.hash f.hash)
    else if fs.any (fun g => g.number == a.number) then .error (.outOfOrder a.number)
    else .error (.missingFile a.number)

/-- THE PLAN: the migrations to apply, in order, or the typed refusal. -/
def plan (files applied : List Migration) : Except Refusal (List Migration) :=
  match checkChain none files with
  | .error e => .error e
  | .ok _ => matchApplied files applied

theorem matchApplied_ok_iff (applied : List Migration) :
    ∀ (files r : List Migration), matchApplied files applied = .ok r ↔ files = applied ++ r := by
  induction applied with
  | nil => intro files r; simp [matchApplied]
  | cons a as ih =>
    intro files r
    cases files with
    | nil => simp [matchApplied]
    | cons f fs =>
      obtain ⟨n, h⟩ := f
      obtain ⟨m, k⟩ := a
      simp only [matchApplied]
      by_cases hn : n = m
      · by_cases hh : h = k
        · subst hn; subst hh; simp [ih]
        · subst hn; simp [hh]
      · simp only [hn, ite_false]
        split <;> simp [hn]

/-- The plan IS the unapplied suffix: it succeeds with `r` exactly when the files are a chain and are the applied list followed by `r`. -/
theorem plan_ok_iff (files applied r : List Migration) :
    plan files applied = .ok r ↔ checkChain none files = .ok () ∧ files = applied ++ r := by
  unfold plan
  cases h : checkChain none files with
  | error e => simp
  | ok u => cases u; simp [matchApplied_ok_iff]

/-- Never reorders: a plan is a suffix of the files, in the files' order. -/
theorem plan_suffix {files applied r : List Migration} (h : plan files applied = .ok r) :
    r <:+ files := by
  obtain ⟨_, e⟩ := (plan_ok_iff _ _ _).1 h
  exact ⟨applied, e.symm⟩

/-- Idempotence: once a plan is applied (the store records its migrations after the applied ones), planning again gives the empty plan. -/
theorem plan_idempotent {files applied r : List Migration} (h : plan files applied = .ok r) :
    plan files (applied ++ r) = .ok [] := by
  obtain ⟨c, e⟩ := (plan_ok_iff _ _ _).1 h
  exact (plan_ok_iff _ _ _).2 ⟨c, by simp [e]⟩

/-- One migration at a time: if `m :: r'` is the plan, applying `m` leaves `r'`. -/
theorem plan_ok_mono {files applied r' : List Migration} {m : Migration}
    (h : plan files applied = .ok (m :: r')) : plan files (applied ++ [m]) = .ok r' := by
  obtain ⟨c, e⟩ := (plan_ok_iff _ _ _).1 h
  exact (plan_ok_iff _ _ _).2 ⟨c, by simp [e]⟩

/-- The plan is empty exactly when the store has applied every file. -/
theorem plan_empty_iff {files applied : List Migration} :
    plan files applied = .ok [] ↔ checkChain none files = .ok () ∧ files = applied := by
  simp [plan_ok_iff]

/-- A recorded hash that differs from the file's is refused, naming the number. -/
theorem plan_mismatch (fs as : List Migration) (n : Nat) (h k : String) (hk : h ≠ k)
    (hc : checkChain none (⟨n, h⟩ :: fs) = .ok ()) :
    plan (⟨n, h⟩ :: fs) (⟨n, k⟩ :: as) = .error (.mismatch n k h) := by
  simp [plan, hc, matchApplied, hk]

/-- An applied number with no file left is refused, naming the number. -/
theorem plan_missingFile (as : List Migration) (a : Migration) :
    plan [] (a :: as) = .error (.missingFile a.number) := by
  simp [plan, checkChain, matchApplied]

/-- The same number twice in a row is refused as a duplicate. -/
theorem plan_duplicate (fs applied : List Migration) (n : Nat) (hs : String) (h2 : String) :
    plan (⟨n, hs⟩ :: ⟨n, h2⟩ :: fs) applied = .error (.duplicate n) := by
  simp [plan, checkChain]

/-- A jump (neither the same number nor its successor) is refused as a gap. -/
theorem plan_gap (fs applied : List Migration) (n m : Nat) (a b : String)
    (h1 : m ≠ n) (h2 : m ≠ n + 1) :
    plan (⟨n, a⟩ :: ⟨m, b⟩ :: fs) applied = .error (.gap n m) := by
  simp [plan, checkChain, h1, h2]

/-! ## Witnesses: every refusal, and the good cases (non-vacuity) -/

private def m1 : Migration := ⟨1, "h1"⟩
private def m2 : Migration := ⟨2, "h2"⟩
private def m3 : Migration := ⟨3, "h3"⟩

/-- Nothing applied: the whole list, in order. -/
example : plan [m1, m2, m3] [] = .ok [m1, m2, m3] := rfl
/-- Some applied: exactly the missing suffix. -/
example : plan [m1, m2, m3] [m1] = .ok [m2, m3] := rfl
/-- All applied: the empty plan. -/
example : plan [m1, m2, m3] [m1, m2, m3] = .ok [] := rfl
/-- No files, none applied: empty. -/
example : plan [] [] = .ok [] := rfl
/-- Idempotence on a concrete case. -/
example : plan [m1, m2, m3] ([m1] ++ [m2, m3]) = .ok [] := rfl
/-- The numbers need not start anywhere in particular. -/
example : plan [⟨7, "a"⟩, ⟨8, "b"⟩] [⟨7, "a"⟩] = .ok [⟨8, "b"⟩] := rfl
/-- gap -/
example : plan [m1, m3] [] = .error (.gap 1 3) := rfl
/-- duplicate -/
example : plan [m1, m1] [] = .error (.duplicate 1) := rfl
/-- mismatch: migration 2 was edited after it was applied. -/
example : plan [m1, m2] [m1, ⟨2, "other"⟩] = .error (.mismatch 2 "other" "h2") := rfl
/-- missingFile: migration 2 was applied and its file is gone. -/
example : plan [m1] [m1, m2] = .error (.missingFile 2) := rfl
/-- missingFile in the middle of the files. -/
example : plan [m2, m3] [m1] = .error (.missingFile 1) := rfl
/-- outOfOrder: migration 2 is applied but migration 1 never was. -/
example : plan [m1, m2] [m2] = .error (.outOfOrder 2) := rfl
/-- The files are judged before the store: a gap is named even when the store matches. -/
example : plan [m1, m3] [m1] = .error (.gap 1 3) := rfl
/-- The hypotheses of `plan_mismatch` can hold. -/
example : checkChain none [m1, m2] = .ok () ∧ ("h1" ≠ "other") := ⟨rfl, by decide⟩

end LungSpec.TelemetryMigrate
