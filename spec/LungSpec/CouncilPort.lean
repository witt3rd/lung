import VbmOrchestrator.Council
import VbmOrchestratorProofs.Council
import LungSpec.InlineAcceptance
import LungSpec.ReviewTool

/-! Story 1.2.5, decisions 0030 §3 and 0040. The supervisor supplies an
accepted policy, never the candidate. The external reviewer port authenticates
the principal, isolates the validated tree, applies the named skill and
returns the signed journal reader's answer bound to the exact request.
This module checks correspondence, not the truth of those port guarantees. -/
namespace LungSpec.CouncilPort
open LeanJson.Compat VbmOrchestrator

structure Policy where
  command : String
  revision : String
  author : String
  roles : List String

private def text (j : Json) (k : String) : Option String := do
  let s ← (j.getObjValAs? String k).toOption
  guard (!s.trimAscii.isEmpty)
  return s

/-- Absence of a selection differs from an invalid or empty selection. -/
def policy (raw : String) : Option Policy := do
  let j ← (Json.parse raw).toOption
  let command ← text j "command"
  guard (command.toList.head? == some '/')
  let roles ← (j.getObjValAs? (List String) "roles").toOption
  guard (!roles.isEmpty && roles.all (fun r => !r.trimAscii.isEmpty) && decide roles.Nodup)
  return ⟨command, ← text j "revision", ← text j "author", roles⟩

/-- No supervisor selection can silently replace a different requested roster. -/
def configure (cfg : Config) (p : Policy) : Option Config :=
  if !p.roles.isEmpty && (cfg.reviewers.isEmpty || cfg.reviewers == p.roles) then
    some {cfg with reviewers := p.roles}
  else none

theorem configured (cfg : Config) (p : Policy) (out : Config) (h : configure cfg p = some out) :
    out.reviewers = p.roles ∧ out.reviewers ≠ [] ∧ out.fuse = cfg.fuse := by
  unfold configure at h
  split at h
  · cases h; simp_all
  · contradiction

structure Request where
  scope : Council.Scope
  round : Nat
  commit : String
  tree : String
  role : String
  assumptions : List String

def Request.json (r : Request) : Json := Json.mkObj ([
  ("delivery", .str r.scope.task), ("base", .str r.scope.base), ("policy", .str r.scope.policy),
  ("author", .str r.scope.author), ("round", toJson r.round), ("commit", .str r.commit),
  ("tree", .str r.tree), ("role", .str r.role)] ++
  (if r.assumptions.isEmpty then [] else [("producer_assumptions",toJson r.assumptions)]))

/-- No launch on absent validation, stale commit, wrong phase or roster. -/
def requests (cfg : Config) (p : Policy) (delivery : String) (s : State)
    (approved : Option InlineAcceptance.Candidate) : Option (Council.Scope × List Request) := do
  let .reviewing n d c := s.phase | none
  let some a := approved | none
  guard (a.commit == c && cfg.reviewers == p.roles && !cfg.reviewers.isEmpty &&
    ![delivery, a.base, c, a.tree, p.revision, p.author].any String.isEmpty)
  let scope : Council.Scope := ⟨delivery, a.base, p.revision, p.author⟩
  return (scope, cfg.reviewers.map fun role => ⟨scope, n, c, a.tree, role, LocalFeedback.qualifications d.outcome⟩)

theorem no_validation (cfg : Config) (p : Policy) (task : String) (s : State) :
    requests cfg p task s none = none := by unfold requests; cases s.phase <;> rfl

/-- A missing report is not a clean review. Recompute the verdict from the
findings and require the port's typed verdict to agree, including for `[]`. -/
def decodeReport (j : Json) : Option VbmWork.Review := do
  guard (!(j.getObjVal? "request_evidence").isOk)
  let findings ← (j.getObjVal? "findings").toOption
  let review ← (ReviewWire.decode (Json.mkObj [("findings",findings)])).toOption
  if text j "verdict" == some (ReviewTool.verdictName (VbmWork.verdict review)) then some review else none

theorem verdict_agrees (j : Json) (review : VbmWork.Review) (h : decodeReport j = some review) :
    text j "verdict" = some (ReviewTool.verdictName (VbmWork.verdict review)) := by
  unfold decodeReport at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h
  · cases h; simp_all
  · contradiction

/-- Compare the entire echoed request before attaching evidence. -/
def receipt (r : Request) (out : IO.Process.Output) : Option Council.Receipt := do
  guard (out.exitCode == 0)
  let j ← (Json.parse out.stdout).toOption
  guard ((j.getObjVal? "request").toOption == some r.json)
  let reviewer ← text j "reviewer"
  let review ← decodeReport j
  return ⟨r.scope, r.round, r.commit, r.role, reviewer, .ok review⟩

theorem receipt_bound (r : Request) (out : IO.Process.Output) (a : Council.Receipt)
    (h : receipt r out = some a) :
    out.exitCode = 0 ∧ a.scope = r.scope ∧ a.round = r.round ∧ a.candidate = r.commit ∧
    a.role = r.role ∧ ∃ j, (Json.parse out.stdout).toOption = some j ∧
      (j.getObjVal? "request").toOption = some r.json ∧ text j "reviewer" = some a.reviewer ∧
      ∃ review, decodeReport j = some review ∧ a.answer = .ok review := by
  simp only [receipt, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, he, j, hj, _, hb, who, hw, review, hr, ha⟩ := h
  cases ha
  refine ⟨?_, rfl, rfl, rfl, rfl, j, hj, ?_, hw, review, hr, rfl⟩
  · unfold guard at he
    split at he
    · exact eq_of_beq ‹_›
    · contradiction
  · unfold guard at hb
    split at hb
    · exact eq_of_beq ‹_›
    · contradiction

def unavailable : VbmOrchestrator.Event := .reviewed [.error ⟨"council evidence unavailable; check the assigned reviewer journal and any evidence-failure.json for this request"⟩]

/-- No raw batch from the port goes to the machine. Any failed call fails
closed, and VBM checks the ordered obligations and distinct identities. -/
def collect {m : Type → Type} [Monad m] (call : Request → m IO.Process.Output)
    (cfg : Config) (p : Policy) (delivery : String) (s : State)
    (approved : Option InlineAcceptance.Candidate) : m VbmOrchestrator.Event := do
  let some (scope, reqs) := requests cfg p delivery s approved | return unavailable
  let replies ← reqs.mapM fun r => receipt r <$> call r
  let some rs := replies.mapM id | return unavailable
  return Council.receive cfg scope s rs

theorem no_launch {m : Type → Type} [Monad m] (call : Request → m IO.Process.Output)
    (cfg : Config) (p : Policy) (task : String) (s : State) (a : Option InlineAcceptance.Candidate)
    (h : requests cfg p task s a = none) : collect call cfg p task s a = pure unavailable := by
  simp [collect, h]

/-- For deterministic port observations the actual batch, not an assumed
review event, must cover the roster and carry no failure or required fix. -/
theorem collect_push_iff (call : Request → IO.Process.Output) (cfg : Config) (p : Policy)
    (task : String) (n : Nat) (d : Delivery) (c : String) (spent : Nat)
    (a : Option InlineAcceptance.Candidate) (target : String) :
    let s : State := ⟨.reviewing n d c, spent⟩
    Action.push target ∈ (step cfg s (collect (m := Id) call cfg p task s a)).2 ↔
    ∃ scope reqs rs, requests cfg p task s a = some (scope, reqs) ∧
      (reqs.map fun r => receipt r (call r)).mapM id = some rs ∧
      target = c ∧ Council.Bound cfg scope n c rs ∧
      (rs.map Council.Receipt.answer).any answerFailed = false ∧
      (rs.map Council.Receipt.answer).flatMap answerFixes = [] := by
  dsimp only
  generalize hs : (State.mk (.reviewing n d c) spent) = s
  cases hr : requests cfg p task s a with
  | none =>
    rw [no_launch (m := Id) call cfg p task s a hr]
    subst s
    simp [pure, unavailable, step, onReviewed, answerFailed, close]
  | some pair =>
    obtain ⟨scope, reqs⟩ := pair
    have hm : reqs.mapM (m := Id) (fun r => receipt r <$> (call r : Id IO.Process.Output)) =
        reqs.map (fun r => receipt r (call r)) := by
      clear hr
      induction reqs with
      | nil => rfl
      | cons a as ih =>
        rw [List.mapM_cons, ih]
        rfl
    simp only [collect, hr, hm, bind, pure]
    cases ha : (reqs.map fun r => receipt r (call r)).mapM id with
    | none => subst s; simp [unavailable, step, onReviewed, answerFailed, close, and_assoc] at ha ⊢; grind
    | some rs => subst s; simp [Council.push_iff, and_assoc] at ha ⊢; grind

private def examplePolicy : Policy := ⟨"/review", "rev", "author", ["spec"]⟩
private def sample : Request := ⟨⟨"task","B","rev","author"⟩,1,"C","T","spec",[]⟩
private def reply (r : Request) (v actor : String) : IO.Process.Output :=
  { exitCode := 0, stderr := "", stdout := (Json.mkObj [("request",r.json),("reviewer",.str actor),
      ("verdict",.str v),("findings",.arr #[])]).compress }
example : configure ⟨1,[]⟩ examplePolicy = some ⟨1,["spec"]⟩ := by decide
#guard (receipt sample (reply sample "clean" "auditor")).isSome
#guard (decodeReport (Json.mkObj [("verdict",.str "clean"),("findings",.arr #[]),
  ("request_evidence",.str "missing")])).isNone
#guard (receipt sample {reply sample "clean" "auditor" with exitCode := 1}).isNone
#guard (receipt sample (reply {sample with round := 2} "clean" "auditor")).isNone
#guard (receipt sample (reply sample "unreviewed" "auditor")).isNone
#guard (receipt sample (reply {sample with tree := "other"} "clean" "auditor")).isNone
#guard (receipt {sample with assumptions := ["counterevidence"]} (reply sample "clean" "auditor")).isNone
private def witness : Json := Json.mkObj [("verdict",.str "clean"),("findings",.arr #[])]
#guard decodeReport witness == some []
#guard (policy "{\"command\":\"/review\",\"author\":\"A\",\"revision\":\"P\",\"roles\":[]}").isNone
private def exercise (v actor : String) : List Action := Id.run do
  let cfg := (configure ⟨10,[]⟩ examplePolicy).getD ⟨10,[]⟩
  let s : State := ⟨.reviewing 1 ⟨"original", .done []⟩ "C", 1⟩
  let e ← collect (fun r => pure (reply r v actor)) cfg examplePolicy "task" s (some ⟨"B","C","T"⟩)
  return (step cfg s e).2
#guard exercise "clean" "auditor" == [.push "C"]
#guard exercise "clean" "author" == [.cleanup]
#guard exercise "unreviewed" "auditor" == [.cleanup]
end LungSpec.CouncilPort
