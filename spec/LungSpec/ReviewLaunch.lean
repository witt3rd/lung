import LungSpec.AgentEnd
import LungSpec.CouncilPort
import LungSpec.Money
import LungSpec.DurablePlan

/-! Story 1.2.5. A trusted operator binds each reviewer to a private session,
a grant and an accepted skill. The candidate supplies none of those. This
port supplies the diff as data; no execution of a candidate checkout. -/
namespace LungSpec.ReviewLaunch
open LeanJson.Compat

structure Job where
  request : Json
  reviewer : String
  base : String
  commit : String
  tree : String
  root : String
  skill : String
  skillDigest : String
  model : String
  allowance : Nat
  fuse : Nat
  calls : Nat
  seconds : Nat

private def text (j : Json) (k : String) : Option String := do
  let v ← (j.getObjValAs? String k).toOption
  guard (!v.isEmpty && v == v.trimAscii.toString && !v.contains '\x00')
  return v

private def oid (s : String) : Bool :=
  (s.length == 40 || s.length == 64) && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- Both the delivery and role must agree with the trusted binding. Object
IDs are full Git coordinates, not rev expressions or command arguments. -/
def job (binding req : Json) : Option Job := do
  for k in ["policy", "delivery", "role", "author"] do
    let v ← text binding k
    guard (text req k == some v)
  let reviewer ← text binding "reviewer"
  guard (text req "author" != some reviewer)
  let root ← text binding "root"
  let skill ← text binding "skill"
  guard (root.startsWith "/" && !skill.startsWith "/" && !(skill.splitOn "/").contains "..")
  let base ← text req "base"
  let commit ← text req "commit"
  let tree ← text req "tree"
  guard ([base, commit, tree].all oid && (← (req.getObjValAs? Nat "round").toOption) > 0)
  let allowance ← Money.ofDecimal (← text binding "allowance_usd")
  let fuse ← Money.ofDecimal (← text binding "fuse_usd")
  let calls ← (binding.getObjValAs? Nat "calls_per_hour").toOption
  let seconds ← (binding.getObjValAs? Nat "wall_s").toOption
  guard (0 < allowance && allowance ≤ fuse && 0 < calls && 0 < seconds)
  return ⟨req,reviewer,base,commit,tree,root,skill,← text binding "skill_sha256",← text binding "model",allowance,fuse,calls,seconds⟩

/-- Pin the role instructions even when validation moves to a later base. -/
def approvedSkill (j : Job) (skill : String) : Bool :=
  !skill.toList.all Char.isWhitespace && DurablePlan.sha256Hex skill == j.skillDigest

theorem skill_bound (j : Job) (skill : String) : approvedSkill j skill = true ↔
    skill.toList.all Char.isWhitespace = false ∧ DurablePlan.sha256Hex skill = j.skillDigest := by
  simp [approvedSkill]

/-- A new invocation cannot reset the review session's money. -/
def remaining (fuse spent : Nat) (known : Bool) : Option Nat :=
  if known && spent < fuse then some (fuse - spent) else none

theorem remaining_iff (fuse spent left : Nat) (known : Bool) :
    remaining fuse spent known = some left ↔ known = true ∧ spent < fuse ∧ left + spent = fuse := by
  cases known <;> simp [remaining]
  omega

example : remaining 10 3 true = some 7 := rfl
example : remaining 10 3 false = none := rfl
example : remaining 10 10 true = none := rfl

structure Meter where
  rounds : Nat
  spent : Nat
  known : Bool

def meter (es : List Entry) : Meter :=
  let e := AgentEnd.endOf false es
  ⟨(ReviewRound.read es).rounds, e.spent, e.spentKnown⟩

/-- Nonzero exit, unpriced calls, a stale or skipped boundary, a shrinking
account or an exhausted fuse cannot authorize a receipt. -/
def advanced (before after : Meter) (exit : UInt32) (fuse : Nat) : Bool :=
  exit == 0 && before.known && after.known && after.rounds == before.rounds + 1 &&
    before.spent ≤ after.spent && after.spent < fuse

theorem advanced_iff (b a : Meter) (rc : UInt32) (f : Nat) :
    advanced b a rc f = true ↔ rc = 0 ∧ b.known = true ∧ a.known = true ∧
      a.rounds = b.rounds + 1 ∧ b.spent ≤ a.spent ∧ a.spent < f := by
  simp [advanced, and_assoc]

example : advanced ⟨1,2,true⟩ ⟨2,3,true⟩ 0 10 = true := by decide
example : advanced ⟨1,2,true⟩ ⟨1,2,true⟩ 0 10 = false := by decide

def receipt (j : Job) (before : Meter) (es : List Entry) (exit : UInt32) : Option Json := do
  let after := meter es
  guard (advanced before after exit j.fuse && ReviewRound.compatible true es)
  let result ← (Json.parse (ReviewRound.line es)).toOption
  let _ ← CouncilPort.decodeReport result
  return result.setObjVal! "request" j.request |>.setObjVal! "reviewer" (.str j.reviewer)
    |>.setObjVal! "spentPico" (toJson (after.spent - before.spent))
    |>.setObjVal! "cumulativePico" (toJson after.spent)

theorem no_stale (j : Job) (es : List Entry) (exit : UInt32) :
    receipt j (meter es) es exit = none := by
  simp [receipt, advanced, guard, failure]

private def request := Json.mkObj [("author", "A"), ("policy", "P"), ("delivery", "D"), ("role", "R"),
  ("round", toJson 1), ("base", .str (String.ofList (List.replicate 40 'a'))),
  ("tree", .str (String.ofList (List.replicate 40 'b'))), ("commit", .str (String.ofList (List.replicate 40 'c')))]
private def binding := request.setObjVal! "reviewer" "B" |>.setObjVal! "root" "/root"
  |>.setObjVal! "skill" "skill" |>.setObjVal! "model" "model" |>.setObjVal! "skill_sha256" "digest"
  |>.setObjVal! "fuse_usd" "1" |>.setObjVal! "allowance_usd" "0.1"
  |>.setObjVal! "calls_per_hour" (toJson 1) |>.setObjVal! "wall_s" (toJson 1)
#guard (job binding request).isSome
example (j : Job) : approvedSkill {j with skillDigest := DurablePlan.sha256Hex "audit"} "audit" = true := by
  rw [skill_bound]; exact ⟨by decide, rfl⟩
#guard (job binding (request.setObjVal! "role" "other")).isNone
#guard (job (binding.setObjVal! "reviewer" "A") request).isNone
end LungSpec.ReviewLaunch
