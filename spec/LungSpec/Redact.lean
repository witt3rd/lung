import LungSpec.Actor
/-! # Redaction at every door (docs/plan.md S4b-17)

Secrets must not enter the context, the journal or a log. Redaction *replaces* a secret unit with a
mask; it never drops one, never grows the text, runs in one linear pass, and is idempotent (redacting
twice is redacting once), so applying it at every door is safe. Generic over the unit type; the
runtime instantiates it with words. Locked specification.
-/
namespace LungSpec

/-- Replace every secret unit by `mask`. -/
def redact {α : Type} (secret : α → Bool) (mask : α) (c : List α) : List α :=
  c.map fun x => if secret x then mask else x

section
variable {α : Type} (secret : α → Bool) (mask : α)

/-- Replaces, never drops. -/
theorem redact_length (c : List α) : (redact secret mask c).length = c.length := by
  simp [redact]

/-- No secret unit survives, provided the mask itself is not secret. -/
theorem redact_clean (hm : secret mask = false) (c : List α) :
    ∀ x ∈ redact secret mask c, secret x = false := by
  intro x hx
  simp only [redact, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  by_cases h : secret y <;> simp [h, hm]

/-- Idempotent: a second pass changes nothing. -/
theorem redact_idempotent (hm : secret mask = false) (c : List α) :
    redact secret mask (redact secret mask c) = redact secret mask c := by
  simp only [redact, List.map_map]
  apply List.map_congr_left
  intro y _
  by_cases h : secret y <;> simp [h, hm]

/-- Non-secret units are untouched, in place. -/
theorem redact_nonsecret (c : List α) (i : Nat) (hi : i < c.length) (h : secret (c[i]) = false) :
    (redact secret mask c)[i]'(by simpa [redact_length] using hi) = c[i] := by
  simp [redact, h]

/-- Nothing is redacted from a context with no secrets. -/
theorem redact_noop (c : List α) (h : ∀ x ∈ c, secret x = false) : redact secret mask c = c := by
  simp only [redact]
  calc c.map (fun x => if secret x then mask else x) = c.map id := by
        apply List.map_congr_left
        intro y hy
        simp [h y hy]
    _ = c := List.map_id c
end

end LungSpec
