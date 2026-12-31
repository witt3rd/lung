import LungSpec.ReviewLaunch
import LungSpec.JudgeRead
import LungSpec.CouncilSelection

/-! Story 1.2.5, decision 0026. One independent yes/no judgment per
specialty in the accepted catalog. Only the validated diff is model input.
Do not classify a patch by filename, or let it supply the criteria. -/
namespace LungSpec.SpecialistJudge
open LeanJson.Compat ReviewLaunch

structure Grant where
  base : String
  commit : String
  tree : String
  model : String
  trail : String
  questions : List (String × JudgeWire.Question)
  request : Json
  required : List String
  prior : List String

def question (j : Json) : Option (String × JudgeWire.Question) := do
  return (← text j "role", .noul (← text j "instructions") (← text j "yes") (← text j "no"))

/-- Require exact assignment and policy agreement before any external call.
The operator authenticates the grant, including authority to send the diff. -/
def bound (binding : Json) (g : Grant) : Bool :=
  let catalog := g.questions.map Prod.fst
  ["delivery", "author", "policy"].all (fun k => (text binding k).isSome && text g.request k == text binding k) &&
    !catalog.isEmpty && decide catalog.Nodup &&
    (g.request.getObjVal? "catalog").toOption == some (toJson catalog) &&
    (g.request.getObjVal? "required").toOption == some (toJson g.required) &&
    (g.required ++ g.prior).all catalog.contains && decide g.required.Nodup && decide g.prior.Nodup &&
    g.trail.startsWith "/" && [g.base,g.commit,g.tree].all oid &&
    (g.request.getObjValAs? Nat "round").toOption.any (· > 0)

def parse (binding request : Json) : Option Grant := do
  let qs ← (← (binding.getObjValAs? (List Json) "roles").toOption).mapM question
  return ⟨← text request "base", ← text request "commit", ← text request "tree",
    ← text binding "model", ← text binding "trail", qs, request,
    ← (binding.getObjValAs? (List String) "required").toOption,
    ← (request.getObjValAs? (List String) "prior").toOption⟩

def grant (binding request : Json) := (parse binding request).filter (bound binding)

theorem grant_iff (b req : Json) (g : Grant) :
    grant b req = some g ↔ parse b req = some g ∧ bound b g = true := by
  simp [grant, Option.filter_eq_some_iff]

abbrev Answers := List (String × Judge.Judgment)

def band : Judge.Judgment → Judge.Tri :=
  Judge.decide1 Judge.Thresholds.default .unsettled id

def chosen (xs : Answers) : List String :=
  (xs.filter fun x => band x.2 == .yes).map Prod.fst

/-- Uncertainty is not a negative answer. No partial approval on a missing
answer, no empty selection, no silent model substitution or unknown cost. -/
def decideRoles (model : String) (usage : JudgeRun.Usage) (xs : Answers) : Option (List String) :=
  if usage.model = some model ∧ usage.cost.isSome = true ∧
      (∀ x ∈ xs, band x.2 ≠ .unsettled) ∧ chosen xs ≠ [] then some (chosen xs) else none

theorem decision_iff (model : String) (u : JudgeRun.Usage) (xs : Answers) (rs : List String) :
    decideRoles model u xs = some rs ↔ u.model = some model ∧ u.cost.isSome = true ∧
      (∀ x ∈ xs, band x.2 ≠ .unsettled) ∧ rs ≠ [] ∧ chosen xs = rs := by
  unfold decideRoles; split <;> simp_all <;> grind

theorem exactly_yes (model : String) (u : JudgeRun.Usage) (xs : Answers) (rs : List String)
    (h : decideRoles model u xs = some rs) (name : String) :
    name ∈ rs ↔ ∃ j, (name, j) ∈ xs ∧ band j = .yes := by
  obtain ⟨_, _, _, _, rfl⟩ := (decision_iff ..).mp h
  simp [chosen]

theorem unsettled_blocks (model : String) (u : JudgeRun.Usage) (xs : Answers) (role : String)
    (j : Judge.Judgment) (h : (role, j) ∈ xs) (hj : band j = .unsettled) : decideRoles model u xs = none := by
  unfold decideRoles; split
  · rename_i ok; exact False.elim (ok.2.2.1 _ h hj)
  · rfl

private def priced : JudgeRun.Usage := { model := some "m", cost := some 7 }
private def yesPair : Answers := [("a",.answer 900),("b",.answer 800),("c",.answer 100)]
example : decideRoles "m" priced yesPair = some ["a","b"] := by decide
example : ("a", .failed) ∈ (("a", .failed) :: yesPair) := by simp
example : decideRoles "m" priced (("d", .answer 500) :: yesPair) = none := by decide
example : decideRoles "m" priced [("c",.answer 100)] = none := by decide
example : decideRoles "m" {priced with cost := none} yesPair = none := by decide
example : decideRoles "other" priced yesPair = none := by decide

/-- The Judge wire checks the answer set against all questions before the
truth table runs. The audit records uncertainty even if no roster is issued. -/
def settle (g : Grant) (reply : Option Json) : Option (List String) :=
  let (xs, u) := JudgeRead.settleReply g.model g.questions reply
  decideRoles g.model u xs

theorem settled_iff (g : Grant) (reply : Option Json) (rs : List String) :
    let (xs, u) := JudgeRead.settleReply g.model g.questions reply
    settle g reply = some rs ↔ u.model = some g.model ∧ u.cost.isSome = true ∧
      (∀ x ∈ xs, band x.2 ≠ .unsettled) ∧ rs ≠ [] ∧ chosen xs = rs := decision_iff ..

/-- The selector returns only judgments. The supervisor unions in required
and previous roles once, with the same catalog, at CouncilSelection.choose. -/
theorem composed (g : Grant) (reply : Option Json) (out : List String)
    (h : (settle g reply).bind (CouncilSelection.roster (g.questions.map Prod.fst) g.required g.prior) = some out) :
    ∀ r, r ∈ out ↔ r ∈ g.required ∨ r ∈ g.prior ∨
      ∃ j, (r,j) ∈ (JudgeRead.settleReply g.model g.questions reply).1 ∧ band j = .yes := by
  obtain ⟨rs, hs, hr⟩ := Option.bind_eq_some_iff.mp h
  intro r
  rw [(CouncilSelection.exact _ _ _ _ _ hr).2.2 r, exactly_yes _ _ _ _ hs r]
  rfl

def audit (g : Grant) (hash : String) (reply : Option Json) : Json :=
  let (xs, u) := JudgeRead.settleReply g.model g.questions reply
  (JudgeRun.record "council" (some hash) xs u).setObjVal! "request" g.request
    |>.setObjVal! "selected" (toJson (settle g reply))

theorem refused_audit (g : Grant) (hash : String) (reply : Option Json) (h : settle g reply = none) :
    let (xs, u) := JudgeRead.settleReply g.model g.questions reply
    audit g hash reply = ((JudgeRun.record "council" (some hash) xs u).setObjVal! "request" g.request).setObjVal! "selected" .null := by
  simp [audit, h]; rfl

theorem no_reply (g : Grant) : settle g none = none := by
  simp [settle, JudgeRead.settleReply, decideRoles]

private def sample := Json.mkObj [("delivery","d"),("author","a"),("policy","p"),("trail","/trail"),
  ("model","m"),("round",toJson 1),("catalog",toJson ["r"]),("prior",.arr #[]),("required",.arr #[]),
  ("roles",.arr #[Json.mkObj [("role","r"),("instructions","Q"),("yes","Y"),("no","N")]])]
private def req := ["base","tree","commit"].foldl (fun j k => j.setObjVal! k (.str (String.ofList (List.replicate 40 'a')))) sample
#guard (grant sample req).isSome
#guard (grant sample (req.setObjVal! "author" "other")).isNone
#guard (grant sample (req.setObjVal! "round" (toJson 0))).isNone
#guard (grant sample (req.setObjVal! "catalog" (.arr #[]))).isNone
#guard (grant sample (req.setObjVal! "base" "HEAD")).isNone
private def positive := Json.mkObj [("model","m"),("usage",Json.mkObj [("cost",toJson 1)]),
  ("answers",Json.mkObj [("r",JudgeWire.noulJson ⟨1,0⟩)])]
#guard (grant sample req).any fun g =>
  ((settle g (some positive)).bind (CouncilSelection.roster (g.questions.map Prod.fst) g.required g.prior)) == some ["r"]
#guard (grant sample req).any fun g => settle g (some (positive.setObjVal! "usage" .null)) == none
end LungSpec.SpecialistJudge
