import LungSpec.CouncilSelection
import LungSpec.ReviewLaunch

/-! USER_STORIES.md 1.2.5: “Missing, duplicate, stale or unresolved required
judgments prevent both manual and automated publication.” vbm-land README
“Mandatory publication authorization”: return the exact subject, not a new
serialization. The supervisor authenticates the live grant (including any
beneficiary decision), selector, prior obligations and successful reviewer
processes. This checks their correspondence, not origin or review quality.
No command, checkout file or author assertion is an authority input. -/
namespace LungSpec.Publication
open LeanJson.Compat VbmOrchestrator
open ReviewLaunch (text oid)

structure Grant where
  subject : Json
  candidate : InlineAcceptance.Candidate
  rules : CouncilSelection.Rules
  delivery : String
  round : Nat
  prior : List String
  principals : Json
  assumptions : List String

/-- The policy blob ID in the lander subject and the council revision in
rules are distinct. The operator binds them together for this recipient. -/
def grant (j : Json) : Option Grant := do
  let s ← (j.getObjVal? "subject").toOption
  let _ ← text s "remote"
  let _ ← text s "ref"
  let a : InlineAcceptance.Candidate := ⟨← text s "base", ← text s "commit", ← text s "tree"⟩
  guard ([a.base, a.commit, a.tree, ← text s "policy"].all oid)
  let rules ← CouncilSelection.rules (← (j.getObjVal? "rules").toOption).compress
  let n ← (j.getObjValAs? Nat "round").toOption
  let prior ← (j.getObjValAs? (List String) "prior").toOption
  guard (n > 0 && decide prior.Nodup && rules.selector.isSome)
  let assumptions ← match j.getObjVal? "producer_assumptions" with
    | .error _ => some []
    | .ok _ => (j.getObjValAs? (List String) "producer_assumptions").toOption
  return ⟨s, a, rules, ← text j "delivery", n, prior, ← (j.getObjVal? "principals").toOption, assumptions⟩

def Grant.scope (g : Grant) : Council.Scope :=
  ⟨g.delivery, g.candidate.base, g.rules.policy.revision, g.rules.policy.author⟩

/-- Reconstruct requests from trusted coordinates, never from the responses. -/
def batch (g : Grant) (roles : List String) (outputs : List IO.Process.Output) : Option (List Council.Receipt) := do
  guard (outputs.length == roles.length)
  (roles.zip outputs).mapM fun (role, out) => do
    let r ← CouncilPort.receipt ⟨g.scope,g.round,g.candidate.commit,g.candidate.tree,role,g.assumptions⟩ out
    guard (r.reviewer == (← text g.principals role))
    return r

def clear (g : Grant) (roles : List String) (rs : List Council.Receipt) : Prop :=
  Council.Bound ⟨0,roles⟩ g.scope g.round g.candidate.commit rs ∧
  (rs.map Council.Receipt.answer).any answerFailed = false ∧
  (rs.map Council.Receipt.answer).flatMap answerFixes = []

instance (g : Grant) (roles : List String) (rs : List Council.Receipt) : Decidable (clear g roles rs) := by
  unfold clear; infer_instance

def selection (g : Grant) (out : IO.Process.Output) := CouncilSelection.answer
  (CouncilSelection.subject g.rules g.delivery g.round g.candidate g.prior) out

def permit (line : String) (g : Grant) (sel : IO.Process.Output) (reviews : List IO.Process.Output) : Option String := do
  guard ((Json.parse line).toOption == some g.subject)
  let chosen ← selection g sel
  let roles ← CouncilSelection.roster g.rules.policy.roles g.rules.required g.prior chosen
  let rs ← batch g roles reviews
  guard (decide (clear g roles rs))
  return "approve " ++ line

/-- The bytes returned to the lander require the granted target, exact
selection, complete ordered receipt batch and no outstanding fix. -/
theorem permit_iff (line : String) (g : Grant) (sel : IO.Process.Output) (reviews : List IO.Process.Output)
    (reply : String) : permit line g sel reviews = some reply ↔
    (Json.parse line).toOption = some g.subject ∧
    ∃ chosen roles rs, selection g sel = some chosen ∧
      CouncilSelection.roster g.rules.policy.roles g.rules.required g.prior chosen = some roles ∧
      batch g roles reviews = some rs ∧ clear g roles rs ∧ "approve " ++ line = reply := by
  simp [permit, guard, Option.bind_eq_some_iff]

/-- No selected, mandatory or previously required role can disappear. -/
theorem coverage (line : String) (g : Grant) (sel : IO.Process.Output) (reviews : List IO.Process.Output)
    (reply : String) (h : permit line g sel reviews = some reply) :
    ∃ chosen roles rs, selection g sel = some chosen ∧ batch g roles reviews = some rs ∧
      clear g roles rs ∧ roles ≠ [] ∧ roles.Nodup ∧
      ∀ r, r ∈ roles ↔ r ∈ g.rules.required ∨ r ∈ g.prior ∨ r ∈ chosen := by
  obtain ⟨_, chosen, roles, rs, hs, hr, hb, hc, _⟩ := (permit_iff ..).mp h
  exact ⟨chosen, roles, rs, hs, hb, hc, CouncilSelection.exact _ _ _ _ _ hr⟩

/-- Only successful process outputs are admissible. Keep their original bytes
rather than reconstructing any verdict or assuming a missing exit was zero. -/
private def output (j : Json) : Option IO.Process.Output := do
  guard ((← (j.getObjValAs? Nat "exit").toOption) == 0)
  return ⟨0, ← (j.getObjValAs? String "stdout").toOption, ""⟩

/-- The trusted adapter supplies the lander line separately from its private
bundle. The latter must never come from the checkout or the producer. -/
def decode (bundle : String) : Option (Grant × IO.Process.Output × List IO.Process.Output) := do
  let j ← (Json.parse bundle).toOption
  let g ← grant (← (j.getObjVal? "grant").toOption)
  let sel ← output (← (j.getObjVal? "selection").toOption)
  let reviews ← (← (j.getObjValAs? (List Json) "reviews").toOption).mapM output
  return (g, sel, reviews)

def authorize (line bundle : String) : Option String :=
  (decode bundle).bind fun (g, sel, reviews) => permit line g sel reviews

theorem authorized (line bundle reply : String) (h : authorize line bundle = some reply) :
    ∃ (g : Grant) (sel : IO.Process.Output) (reviews : List IO.Process.Output), decode bundle = some (g,sel,reviews) ∧
      (Json.parse line).toOption = some g.subject ∧ permit line g sel reviews = some reply ∧
      "approve " ++ line = reply := by
  obtain ⟨⟨g,sel,reviews⟩,hd,hp⟩ := Option.bind_eq_some_iff.mp h
  have hp' : permit line g sel reviews = some reply := hp
  obtain ⟨hs, _, _, _, _, _, _, _, eq⟩ := (permit_iff ..).mp hp'
  exact ⟨g, sel, reviews, hd, hs, hp', eq⟩

private def ok (j : Json) : IO.Process.Output := ⟨0,j.compress,""⟩
private def hash (c : Char) := String.ofList (List.replicate 40 c)
private def target := Json.mkObj [("remote","origin"),("ref","refs/heads/main"),
  ("base",.str (hash 'a')),("commit",.str (hash 'b')),("tree",.str (hash 'c')),("policy",.str (hash 'd'))]
private def sample : Grant := ⟨target, ⟨hash 'a',hash 'b',hash 'c'⟩,
  ⟨⟨"/review","P","author",["spec"]⟩,some "/select",["spec"]⟩,
  "task",1,[],Json.mkObj [("spec","auditor")],[]⟩
private def picked := ok (Json.mkObj [("request", CouncilSelection.subject sample.rules "task" 1 sample.candidate []),
  ("selected",toJson ["spec"])])
private def reviewed := ok (Json.mkObj [("request", (CouncilPort.Request.mk sample.scope 1 (hash 'b') (hash 'c') "spec" []).json),
  ("reviewer","auditor"),("verdict","clean"),("findings",.arr #[])])
private def line := target.compress ++ "\n"
private def evidence (o : IO.Process.Output) := Json.mkObj [("exit",toJson o.exitCode.toNat),("stdout",.str o.stdout)]
private def witness := Json.mkObj [("grant", Json.mkObj [("subject",target),("delivery","task"),
  ("round",toJson 1),("prior",.arr #[]),("principals",sample.principals),
  ("rules",Json.mkObj [("selector","/select"),("command","/review"),("author","author"),
    ("revision","P"),("roles",toJson ["spec"]),("required",toJson ["spec"])])]),
  ("selection", evidence picked),("reviews",.arr #[evidence reviewed])]
#guard authorize line witness.compress == some ("approve " ++ line)
#guard permit line sample picked [reviewed] == some ("approve " ++ line)
#guard (permit line sample picked []).isNone
#guard (permit line sample picked [reviewed,reviewed]).isNone
#guard (permit line {sample with round := 2} picked [reviewed]).isNone

/-- Synthetic grant and process outputs (not an authentication proof): exact-match
and mismatch witnesses for a producer rebuttal at the full `authorize` boundary. -/
private def disputedFinding := "dispute finding: Spec.foo is total on validated inputs"
private def rebuttalGrant (xs : List String) : Json :=
  (witness.getObjValD "grant").setObjVal! "producer_assumptions" (toJson xs)
private def rebuttalReview (xs : List String) : IO.Process.Output :=
  ok (Json.mkObj [
    ("request", (CouncilPort.Request.mk sample.scope 1 (hash 'b') (hash 'c') "spec" xs).json),
    ("reviewer", "auditor"), ("verdict", "clean"), ("findings", .arr #[])])
private def rebuttalBundle (grantAssumptions reviewAssumptions : List String) : Json :=
  Json.mkObj [
    ("grant", rebuttalGrant grantAssumptions),
    ("selection", evidence picked),
    ("reviews", .arr #[evidence (rebuttalReview reviewAssumptions)])]
#guard authorize line (rebuttalBundle [disputedFinding] [disputedFinding]).compress == some ("approve " ++ line)
#guard (authorize line (rebuttalBundle [] [disputedFinding]).compress).isNone
#guard (authorize line (rebuttalBundle [disputedFinding] []).compress).isNone
#guard (authorize line (rebuttalBundle [disputedFinding] ["dispute finding: Spec.bar is total on validated inputs"]).compress).isNone
#guard (authorize line (rebuttalBundle [disputedFinding] [disputedFinding, "extra assumption"]).compress).isNone
end LungSpec.Publication
