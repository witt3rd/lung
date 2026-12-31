import LungSpec.OrchestrateLanderRead
import LungSpec.AcceptanceDispatch

/-! Independent task acceptance §§1–5, simplified: one supervisor, one trusted
assessment port, one ordinary lander. The port must check the scope, binding,
lease and isolated candidate, recording its result durably before returning.
The supervisor never interprets diagnostics as a verdict. A pass is consumed
by one push in this process; restart cannot recover a publication capability. -/
namespace LungSpec.InlineAcceptance
open LeanJson.Compat VbmOrchestrator OrchestrateLanderRead

structure Gate where
  assessor : String
  lander : String
  delivery : String

/-- Required work uses operator-owned absolute executables only. -/
def gateOf (request assessor lander : Option String) : Option Gate := do
  let d ← request
  let a ← assessor
  let l ← lander
  guard (!d.isEmpty && a.toList.head? == some '/' && l.toList.head? == some '/')
  return ⟨a,l,d⟩

/-- Pass the delivery identity to the gate, never the worker's prompt. -/
def delivery (claim : Json) (project task : String) : Option String := do
  let msg ← (claim.getObjVal? "msg" >>= Json.getNat?).toOption
  let gen ← (claim.getObjVal? "gen" >>= Json.getNat?).toOption
  guard (msg > 0 && gen > 0)
  return (Json.mkObj [("project",Json.str project),("task",Json.str task),
    ("message",toJson msg),("generation",toJson gen)]).compress

structure Candidate where
  base : String
  commit : String
  tree : String
  deriving DecidableEq

/-- Bind only the validated vbm-land summary, never the worker's pre-rebase SHA. -/
def candidate (out : IO.Process.Output) : Option Candidate := do
  let s ← (readOutput out.stdout out.exitCode.toNat).toOption
  guard (s.result == .validated && s.exit == 0)
  let j ← (Json.parse (← lastLine out.stdout)).toOption
  let base ← optStr j "validated_base"
  let tree ← optStr j "validated_tree"
  let c ← s.sha
  guard (![base,tree,c].any String.isEmpty)
  return ⟨base,c,tree⟩

/-- The deployment supplies the isolated evaluator outside the checkout. It
receives only public coordinates; its private inputs never enter a repair prompt. -/
def assessArgs (g : Gate) (c : Candidate) (dir : String) : IO.Process.SpawnArgs :=
  { cmd := "/usr/bin/env", cwd := some "/",
    args := #["-i", g.assessor, g.delivery, c.base, c.commit, c.tree, dir] }

inductive Answer | passed | rejected | unavailable deriving DecidableEq

def answer (out : IO.Process.Output) : Answer :=
  match out.exitCode, out.stdout with
  | 0, "passed\n" => .passed
  | 0, "rejected\n" => .rejected
  | _, _ => .unavailable

/-- Use the existing validation/repair transition, not optional review (which
is skipped when there are no reviewers). No private test details are carried. -/
def finish (c : Candidate) : Answer → Option Candidate × Event
  | .passed => (some c, .validated (.passed c.commit))
  | .rejected => (none, .validated (.failed "independent acceptance rejected the candidate"))
  | .unavailable => (none, .validated (.unavailable "independent acceptance unavailable"))

def exactArgs (lander : String) (approved : Option Candidate) (sha : String) : Option (Array String) := do
  let c ← approved
  guard (sha == c.commit)
  return #[lander, "--expected-base", c.base]

abbrev publishArgs (g : Gate) := exactArgs g.lander

/-- The authorized command uses the validated base and only the assessed commit. -/
theorem publish_iff (g : Gate) (c : Candidate) (v : Answer) (sha : String) :
    (publishArgs g (finish c v).1 sha).isSome = true ↔ v = .passed ∧ sha = c.commit := by
  cases v <;> simp [publishArgs, exactArgs, finish, guard] <;> split <;> simp_all

theorem restart_blocks (g : Gate) (sha : String) : publishArgs g none sha = none := rfl

/-- No grant survives another validation, a failed check, or a push attempt. -/
def validate {m : Type → Type} [Monad m] (save : Option Candidate → m Unit)
    (run : m IO.Process.Output) (assess : Option (Candidate → m Answer)) : m Event := do
  save none
  let out ← run
  match candidate out with
  | some c =>
    -- An explicit acceptance exemption still needs the exact validated
    -- candidate for council review. No assessor verdict is manufactured.
    let some evaluate := assess | do
      save (some c)
      return .validated (.passed c.commit)
    let (grant, event) := finish c (← evaluate c)
    save grant
    return event
  | none =>
    match readOutput out.stdout out.exitCode.toNat with
    | .ok s => match s.result with
      | .tier1 => return .validated (.failed "candidate checks failed")
      | .conflict => return .validated (.conflict "rebase conflict")
      | .moved => return .validated .moved
      | _ => return .validated (.unavailable "validation did not yield an exact candidate")
    | .error _ => return .validated (.unavailable "validation unavailable")

def push {m : Type → Type} [Monad m] (lander : String) (takeGrant : m (Option Candidate))
    (sha : String) (send : Array String → m Event) : m Event := do
  let some cmd := exactArgs lander (← takeGrant) sha
    | return .pushed (.refused "no matching acceptance")
  send cmd

private def sample : Candidate := ⟨"B", "C", "T"⟩
private def gate : Gate := ⟨"/assess", "/land", "delivery"⟩
example : publishArgs gate (finish sample .passed).1 "C" = some #["/land", "--expected-base", "B"] := rfl
example : publishArgs gate (finish sample .passed).1 "D" = none := rfl
example : publishArgs gate (finish sample .rejected).1 "C" = none := rfl
example : publishArgs gate (finish sample .unavailable).1 "C" = none := rfl
end LungSpec.InlineAcceptance
