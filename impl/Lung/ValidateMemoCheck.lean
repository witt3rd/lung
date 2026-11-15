import LungSpec.ValidateMemo
/-! # The memoization decision, on vectors

`LungSpec.ValidateMemo.answer` decides, for one validation stage, whether an earlier verdict may be reused. This suite runs it on a fixed table of cases (the reasons a reuse must NOT happen, and
the ones where it must) and compares each with the answer the spec's own proofs require. The suite can fail, and is shown to: three mutants of the decision (one that forgets the set of files the
patterns match, one that ignores the environment, one that reuses an impure stage) must each disagree with the table on at least one case, or the suite says so and fails. Test code: not part of
what `lung-agent` executes. -/
namespace Lung.ValidateMemoCheck
open LungSpec.ValidateMemo

/-- Reads `a` and `b`; green when `a` has digest `1`. -/
def fixed : Stage := demo

/-- Reads whichever of `src/a`, `src/b`, `src/c` exist (a pattern: a NEW file it matches changes what it reads); green when every file it reads has digest `ok`. -/
def listed : Stage where
  name := "listed"
  pure := true
  expand := fun v => ["src/a", "src/b", "src/c"].filter (fun p => (v p).isSome)
  run := fun v => (["src/a", "src/b", "src/c"].filter (fun p => (v p).isSome)).all (fun p => v p == some "ok")

/-- The same as `fixed` but not pure (it read the clock or the network): never reusable. -/
def impure : Stage := { demo with name := "impure", pure := false }

structure Case where
  label : String
  stage : Stage
  now : View
  env : Digest
  store : List Record
  expect : Option Bool

def t (xs : List (Path × Digest)) : View := View.ofList xs
def ran (s : Stage) (xs : List (Path × Digest)) (env : Digest) : Record := recordOf s (t xs) env

def cases : List Case := [
  ⟨"unchanged inputs: reuse the green verdict", fixed, t [("a", "1"), ("b", "x")], "e", [ran fixed [("a", "1"), ("b", "x")] "e"], some true⟩,
  ⟨"a path nothing reads changed: reuse", fixed, t [("a", "1"), ("b", "x"), ("c", "new")], "e", [ran fixed [("a", "1"), ("b", "x"), ("c", "old")] "e"], some true⟩,
  ⟨"a read path changed digest: run", fixed, t [("a", "2"), ("b", "x")], "e", [ran fixed [("a", "1"), ("b", "x")] "e"], none⟩,
  ⟨"a read path was deleted: run", fixed, t [("a", "1")], "e", [ran fixed [("a", "1"), ("b", "x")] "e"], none⟩,
  ⟨"a read path was created (it was absent before): run", fixed, t [("a", "1"), ("b", "x")], "e", [ran fixed [("a", "1")] "e"], none⟩,
  ⟨"a new file the pattern matches appeared: run", listed, t [("src/a", "ok"), ("src/b", "ok"), ("src/c", "ok")], "e", [ran listed [("src/a", "ok"), ("src/b", "ok")] "e"], none⟩,
  ⟨"the environment (command or tools) changed: run", fixed, t [("a", "1"), ("b", "x")], "e2", [ran fixed [("a", "1"), ("b", "x")] "e"], none⟩,
  ⟨"a stage that is not pure: run even on identical inputs", impure, t [("a", "1"), ("b", "x")], "e", [ran impure [("a", "1"), ("b", "x")] "e"], none⟩,
  ⟨"no record at all: run", fixed, t [("a", "1"), ("b", "x")], "e", [], none⟩,
  ⟨"a red verdict on identical inputs is reused as red", fixed, t [("a", "2"), ("b", "x")], "e", [ran fixed [("a", "2"), ("b", "x")] "e"], some false⟩,
  ⟨"the second of two records matches: it is found", fixed, t [("a", "1"), ("b", "x")], "e", [ran fixed [("a", "9"), ("b", "x")] "e", ran fixed [("a", "1"), ("b", "x")] "e"], some true⟩,
  ⟨"a record of another stage is not used", fixed, t [("a", "1"), ("b", "x")], "e", [ran listed [("src/a", "ok")] "e"], none⟩]

/-- A MUTANT that compares only the digests of the paths the record names, and forgets the set the patterns match now: a new file a pattern matches would be missed. -/
def mutantNoSet (s : Stage) (v : View) (env : Digest) (store : List Record) : Option Bool :=
  if s.pure then (store.find? (fun r => r.stage == s.name && r.env == env && r.seen.all (fun q => v q.1 == q.2))).map (·.result) else none

/-- A MUTANT that ignores the environment: a changed command or toolchain would not invalidate. -/
def mutantNoEnv (s : Stage) (v : View) (_env : Digest) (store : List Record) : Option Bool :=
  if s.pure then (store.find? (fun r => r.stage == s.name && r.seen.map Prod.fst == s.expand v && r.seen.all (fun q => v q.1 == q.2))).map (·.result) else none

/-- A MUTANT that reuses an impure stage. -/
def mutantImpure (s : Stage) (v : View) (env : Digest) (store : List Record) : Option Bool :=
  (store.find? (fun r => r.matches s v env)).map (·.result)

def selfTest : IO UInt32 := do
  let mut bad := 0
  for c in cases do
    let got := answer c.stage c.now c.env c.store
    if got != c.expect then
      IO.eprintln s!"[validate memo] {c.label}: expected {repr c.expect}, got {repr got}"
      bad := bad + 1
  let muts : List (String × (Stage → View → Digest → List Record → Option Bool)) :=
    [("forgets the matched set", mutantNoSet), ("ignores the environment", mutantNoEnv), ("reuses an impure stage", mutantImpure)]
  let mut caught := 0
  for (name, m) in muts do
    let disagree := cases.filter (fun c => m c.stage c.now c.env c.store != c.expect)
    if disagree.isEmpty then
      IO.eprintln s!"[validate memo] the mutant that {name} agrees with the table on every case: the suite cannot tell it from the spec"
      bad := bad + 1
    else caught := caught + 1
  if bad == 0 then
    IO.println s!"validate memo: {cases.length} cases agree with the spec's answers, and all {caught} mutants are caught"
    return 0
  else
    IO.eprintln s!"[validate memo] FAILED: {bad} problem(s)"
    return 1

end Lung.ValidateMemoCheck
