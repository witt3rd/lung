import LungSpec.OrchestrateLanderRead

/-! USER_STORIES 2.2.4 and 1.2.5. In 8300 a missing test fixture produced
an instruction to edit a proof. The trusted exact lander can instead report
an unavailable environment or a completed local repair. Neither is evidence
against the producer. A repaired environment buys a new validation, never a
pass, never an agent turn. The port owns disclosure and remediation; its
structured reason, conflict files and released report must be producer-safe.
Never inspect diagnostic prose, read a supplied path or relay private stderr. -/
namespace LungSpec.LocalFeedback
open LeanJson.Compat VbmOrchestrator OrchestrateLanderRead

inductive Response where
  | checks (report : String)
  | conflict (report : String)
  | restored
  | unavailable (reason : String)
  | moved
  deriving DecidableEq

def invalid := Response.unavailable "validation failed without usable diagnostic evidence"

/-- An explicit extension is closed: malformed evidence cannot fall through
into a request for a speculative source edit. The caller checks process exit. -/
def failure (s : Summary) (extra : Option Json) : Response :=
  match s.result, s.exit, extra with
  | .tier1, 13, some j =>
    match optStr j "kind", optStr j "report" with
    | some "restored", _ => .restored
    | some "environment", some r => if blank r then invalid else .unavailable r
    | some "checks", some r => if blank r then invalid else .checks r
    | _, _ => invalid
  | .tier1, 13, none =>
    match s.reason with
    | some r => if blank r then invalid else .checks r
    | none => invalid
  | .conflict, 11, none => .conflict (conflictText s)
  | .moved, 16, none => .moved
  | _, _, _ => invalid

def response (out : IO.Process.Output) : Response := Id.run do
  let .ok s := readOutput out.stdout out.exitCode.toNat | return invalid
  let some line := lastLine out.stdout | return invalid
  let .ok j := Json.parse line | return invalid
  return failure s (j.getObjVal? "producer_feedback").toOption

def event : Response → Event
  | .checks r => .validated (.failed r)
  | .conflict r => .validated (.conflict r)
  | .unavailable r => .validated (.unavailable r)
  | .moved => .validated .moved
  | .restored => .validated (.unavailable "validation environment still unstable after recovery")

/-- Reuse the exact invocation, not a new candidate or producer session.
A second restoration without a result is a terminal exception. -/
def revalidate {m : Type → Type} [Monad m] (run : m IO.Process.Output) : m IO.Process.Output := do
  let out ← run
  if response out = .restored then run else pure out

/-- Exactly the next observation after recovery; all other executions keep
both the first result and its final state. -/
theorem attempts {σ : Type} (run : StateM σ IO.Process.Output) (start : σ) :
    (revalidate run).run start =
      if response (run.run start).1 = .restored then run.run (run.run start).2 else run.run start := by
  simp [revalidate,StateT.run,bind,StateT.bind,pure]
  split <;> simp_all <;> split <;> rfl

theorem no_approval (r : Response) (c : String) : event r ≠ .validated (.passed c) := by
  cases r <;> simp [event]

theorem restored_iff (s : Summary) (extra : Option Json) :
    failure s extra = .restored ↔ s.result = .tier1 ∧ s.exit = 13 ∧
      ∃ j, extra = some j ∧ optStr j "kind" = some "restored" := by
  unfold failure
  unfold invalid
  grind

theorem environment_terminal (s : Summary) (j : Json) (r : String)
    (h : s.result = .tier1) (e : s.exit = 13) (k : optStr j "kind" = some "environment")
    (v : optStr j "report" = some r) (b : blank r = false) :
    event (failure s (some j)) = .validated (.unavailable r) := by
  simp [failure,h,e,k,v,b,event]

private def red : Summary := ⟨.tier1,13,none,some "failed stage",some "/private",[]⟩
#guard failure red (some (Json.mkObj [("kind","restored")])) == .restored
#guard failure red (some (Json.mkObj [("kind","environment"),("report","offline")])) == .unavailable "offline"
#guard failure red none == .checks "failed stage"
#guard failure red (some .null) == invalid
#guard response ⟨13,r#"{"result":"tier1","exit":13,"producer_feedback":{"kind":"restored"}}"#,""⟩ == .restored
#guard response ⟨13,r#"{"result":"tier1","exit":13,"producer_feedback":{"kind":"checks","report":"diagnostic"}}"#,"private"⟩ == .checks "diagnostic"
#guard response ⟨1,r#"{"result":"tier1","exit":13,"reason":"bad"}"#,""⟩ == invalid

/-- The producer's typed qualifications are testimony, not an approval.
No free-text scraping or private tool transcripts, even on unchanged HEAD. -/
def qualifications : VbmWork.Outcome → List String
  | .doneWithAssumptions xs _ => xs
  | _ => []

theorem qualifications_exact (xs : List String) (cs : List VbmWork.Citation) :
    qualifications (.doneWithAssumptions xs cs) = xs := rfl
end LungSpec.LocalFeedback
