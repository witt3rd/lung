import LungSpec.Spend
import LungSpec.WorkSteps

/-! Restricted worker preflight. This checks a single read snapshot, not a
    reservation. Only the store can serialize concurrent spending. -/
namespace LungSpec.WorkerFunding
open LeanJson.Compat

structure Balance where
  provider : String
  allowance : String
  remaining : Nat
  held : Nat
  floor : Nat

/-- Story 1.2.2: an unconsumed hold already covers this job. The store
    binds it to this delivery; preflight must not demand two fuses. No ledger
    change or execution authority follows from this projection. -/
def otherHolds (provider allowance : String) (amount : Nat) (b : Balance) : Balance :=
  if b.provider == provider && b.allowance == allowance && amount ≤ b.held then
    { b with held := b.held - amount }
  else b

theorem otherHolds_conservation (b : Balance) (amount : Nat) (h : amount ≤ b.held) :
    (otherHolds b.provider b.allowance amount b).held + amount = b.held := by
  simp [otherHolds, h, Nat.sub_add_cancel]

theorem otherHolds_foreign (b : Balance) (p a : String) (amount : Nat)
    (h : b.provider ≠ p ∨ b.allowance ≠ a) : otherHolds p a amount b = b := by
  rcases h with hp | ha <;> simp_all [otherHolds]

example : (otherHolds "p" "a" 4 ⟨"p","a",5,4,1⟩).held = 0 ∧
    (otherHolds "p" "a" 4 ⟨"p","b",5,4,1⟩).held = 4 := by decide +kernel

def eligible (balances : List Balance) (provider allowance : String) (exposure : Nat) : Bool :=
  match balances.filter (fun b => b.provider == provider && b.allowance == allowance) with
  | [b] => exposure > 0 && Spend.admit b.remaining (b.held + b.floor) exposure -- tier1-allow: Spend.admit checks the whole fuse
  | _ => false

theorem eligible_bound (bs : List Balance) (p a : String) (n : Nat)
    (h : eligible bs p a n = true) :
    ∃ b ∈ bs, b.provider = p ∧ b.allowance = a ∧ 0 < n ∧ b.held + n + b.floor ≤ b.remaining := by
  unfold eligible at h
  split at h
  · rename_i b eq
    have hm : b ∈ bs.filter (fun row => row.provider == p && row.allowance == a) := by rw [eq]; simp
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
    have both := Bool.and_eq_true_iff.mp h
    refine ⟨b, hm.1, hm.2.1, hm.2.2, of_decide_eq_true both.1, ?_⟩
    rw [Nat.add_right_comm]
    exact Spend.admit_bound b.remaining (b.held + b.floor) n both.2
  · contradiction

private def sample : Balance := ⟨"p", "a", 20, 4, 1⟩
example : eligible [sample] "p" "a" 15 = true ∧ eligible [sample] "p" "a" 16 = false ∧
    eligible [sample] "p" "other" 1 = false ∧ eligible [sample, sample] "p" "a" 1 = false := by decide +kernel

/-- Avoid a separate billable classifier call. Use the requested class or the
    enrolled project's default, with the same resolver as ordinary work. -/
def answer (item : Json) : Json := Json.mkObj [
  ("class", (WorkRun.member item "route_class").getD .null),
  ("reasoning", (WorkRun.member item "route_reasoning").getD .null)]

def sql : String := "select (to_jsonb(r) || jsonb_build_object('balances',coalesce((select jsonb_agg(to_jsonb(f)) from lung_worker.funding f where f.project_id=r.project_id and f.host_id=r.host_id),'[]'::jsonb)))::text from lung_worker.routing r"

def decode (j : Json) : Except String Balance := do
  return ⟨← j.getObjValAs? String "provider_ref", ← j.getObjValAs? String "allowance_id",
    ← j.getObjValAs? Nat "remaining_pico", ← j.getObjValAs? Nat "held_pico", ← j.getObjValAs? Nat "floor_pico"⟩

def resolve (host project : String) (prof item : Json) (lines : List String)
    (scopeNames : String → Option (List String)) (pending : Option (String × String × Nat)) : Except String WorkSteps.ResolvedRoute := do
  let profile ← ProviderConfig.workerRouting host project lines
  let some cfg := profile | throw "missing worker profile"
  let [line] := lines | throw "missing worker snapshot"
  let .arr rows ← (← Json.parse line).getObjVal? "balances" | throw "missing worker balances"
  let balances ← rows.toList.mapM decode
  let ans := answer item
  let cls := ((WorkSteps.answerOf (some ans)).cls).getD cfg.models.routeDefault.val
  -- Refuse invalid task budgets before reserving. The database still requires
  -- the full enrolled exposure (0072), even for a smaller execution fuse.
  let _ ← (WorkProfile.profileForTask item prof (some cls)).mapError fun _ => "invalid worker limits"
  let ceiling ← (WorkProfile.fuseOf prof (some cls)).mapError fun _ => "invalid worker fuse"
  let some exposure := WorkPrompt.picoOfUsd ceiling | throw "invalid worker fuse"
  let balances := match pending with
    | some (provider, allowance, n) =>
      if n == exposure then balances.map (otherHolds provider allowance n) else balances
    | none => balances
  let obs := fun ref =>
    let ok := cfg.providers.any fun p => p.ref.val == ref && eligible balances ref p.allowance.id exposure
    (⟨none, if ok then .ok else .exhausted⟩ : ProviderFailover.ProviderObs)
  let rr ← WorkSteps.resolveForWork project prof (some ans) (.ok profile) obs scopeNames
  unless eligible balances rr.resolved.providerRef rr.resolved.allowanceId exposure do
    throw "worker funding unavailable"
  return rr

end LungSpec.WorkerFunding
