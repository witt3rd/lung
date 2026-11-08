import Init
/-! # BriefLint: pool admission refuses a brief that cannot succeed
A brief arrives split into words (`List String`); splitting is the boundary job, not this module. `lint words` names the
`Reason`s admission refuses it for: `runsTier1` (a `deniedTier1` word), `needsNetwork` (a `deniedNet` word),
`noStopClause` (no `stopWords` word). **Excuse rule, exactly as implemented:** a denied word is allowed only when the
word list also contains `NOT`; nothing else excuses it, so `Do NOT run scripts/tier1.sh` is a list holding `NOT`.
`noStopClause` has no excuse. Unwired: no `impl/` file imports this. -/
namespace LungSpec
namespace BriefLint

/-- Why pool admission refuses a brief. -/
inductive Reason where | runsTier1 | needsNetwork | noStopClause deriving Repr, DecidableEq
/-- The words a brief may not name: the gate the lander runs, never the worker. -/
def deniedTier1 : List String := ["scripts/tier1.sh"]
/-- The words a brief may not name: network and installer clients. -/
def deniedNet : List String := ["curl", "wget", "pip", "npm", "apt", "mise-install"]
/-- The words a brief must name at least one of: how the run stops and what it reports. -/
def stopWords : List String := ["stop", "report"]
def excused (words : List String) : Bool := words.contains "NOT"
def mentions (denied words : List String) : Bool := words.any fun w => denied.contains w
/-- The brief names a member of `denied` and is not excused. -/
def denied (denied words : List String) : Bool := mentions denied words && !excused words
/-- **The lint**: every reason pool admission refuses this brief for, in a fixed order. -/
def lint (words : List String) : List Reason := (if denied deniedTier1 words then [.runsTier1] else []) ++
  (if denied deniedNet words then [.needsNetwork] else []) ++ (if mentions stopWords words then [] else [.noStopClause])
/-- **A mention, read out**: the brief names some member of `denied`. -/
theorem mentions_eq_true {d w : List String} : mentions d w = true ↔ ∃ x ∈ w, x ∈ d := by
  unfold mentions; rw [List.any_eq_true]; exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, List.contains_iff_mem.1 h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, List.contains_iff_mem.2 h⟩⟩
/-- **A refusal, read out**: an unexcused denied word is a named denied word in a list with no `NOT`. -/
theorem denied_eq_true {d w : List String} : denied d w = true ↔ (∃ x ∈ w, x ∈ d) ∧ "NOT" ∉ w := by
  unfold denied; rw [Bool.and_eq_true, mentions_eq_true]
  exact and_congr_right fun _ => by unfold excused; cases h : w.contains "NOT" <;> simp_all
/-- **Which reasons a brief has**: exactly the refused ones. -/
theorem mem_lint_iff (w : List String) (r : Reason) : r ∈ lint w ↔ (r = .runsTier1 ∧ denied deniedTier1 w = true) ∨
    (r = .needsNetwork ∧ denied deniedNet w = true) ∨ (r = .noStopClause ∧ mentions stopWords w = false) := by
  unfold lint; rw [List.mem_append, List.mem_append, or_assoc]
  by_cases h₁ : denied deniedTier1 w = true <;> by_cases h₂ : denied deniedNet w = true <;>
    by_cases h₃ : mentions stopWords w = true <;> simp_all
/-- **An empty brief is refused for one reason only**: it has no stop clause. -/
theorem lint_nil : lint [] = [.noStopClause] := by decide
/-- **A denied word without the excuse is refused**: the gate is `runsTier1`, a network client `needsNetwork`. -/
theorem runsTier1_mem {w : List String} (h : ∃ x ∈ w, x ∈ deniedTier1) (hn : "NOT" ∉ w) : .runsTier1 ∈ lint w :=
  (mem_lint_iff w _).2 (Or.inl ⟨rfl, denied_eq_true.2 ⟨h, hn⟩⟩)
theorem needsNetwork_mem {w : List String} (h : ∃ x ∈ w, x ∈ deniedNet) (hn : "NOT" ∉ w) : .needsNetwork ∈ lint w :=
  (mem_lint_iff w _).2 (Or.inr (Or.inl ⟨rfl, denied_eq_true.2 ⟨h, hn⟩⟩))
/-- **The excuse excuses both**: a brief holding `NOT` is never refused for a denied word, stop clause or not. -/
theorem excused_lint {w : List String} (h : "NOT" ∈ w) : .runsTier1 ∉ lint w ∧ .needsNetwork ∉ lint w := by
  have hd : ∀ d : List String, denied d w = false := by
    intro d; cases hx : denied d w <;> simp_all [denied_eq_true]
  constructor <;> rw [mem_lint_iff] <;> simp [hd]
/-- **The lint is empty exactly when the brief is admissible**: it names a stop word and no unexcused denied word. -/
theorem lint_eq_nil_iff (w : List String) : lint w = [] ↔ (∃ s ∈ w, s ∈ stopWords) ∧ denied deniedTier1 w = false ∧
    denied deniedNet w = false := by
  constructor
  · intro h
    have hnot : ∀ r : Reason, r ∉ lint w := by rw [h]; simp
    have h₁ : denied deniedTier1 w = false := by
      cases hx : denied deniedTier1 w with
      | false => rfl
      | true => exact absurd ((mem_lint_iff w _).2 (Or.inl ⟨rfl, hx⟩)) (hnot _)
    have h₂ : denied deniedNet w = false := by
      cases hx : denied deniedNet w with
      | false => rfl
      | true => exact absurd ((mem_lint_iff w _).2 (Or.inr (Or.inl ⟨rfl, hx⟩))) (hnot _)
    refine ⟨?_, h₁, h₂⟩
    cases hx : mentions stopWords w with
    | false => exact absurd ((mem_lint_iff w _).2 (Or.inr (Or.inr ⟨rfl, hx⟩))) (hnot _)
    | true => exact mentions_eq_true.1 hx
  · rintro ⟨⟨s, hs, hsw⟩, h₁, h₂⟩
    rw [List.eq_nil_iff_forall_not_mem]
    have h₃ : mentions stopWords w = true := mentions_eq_true.2 ⟨s, hs, hsw⟩
    intro r hr
    rcases (mem_lint_iff w r).1 hr with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at h₁; exact absurd h₁ (by simp)
    · rw [h] at h₂; exact absurd h₂ (by simp)
    · rw [h₃] at h; exact absurd h (by decide)
/-- **Adding a word never removes the stop clause** unless the word added is itself a stop word. -/
theorem noStopClause_cons {x : String} {w : List String} (h : .noStopClause ∈ lint w) (hx : x ∉ stopWords) :
    .noStopClause ∈ lint (x :: w) := by
  rw [mem_lint_iff] at h ⊢
  have h₃ : mentions stopWords w = false := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> try exact absurd h (by decide)
    exact h
  refine Or.inr (Or.inr ⟨rfl, ?_⟩)
  unfold mentions at h₃ ⊢; rw [List.any_cons, h₃, Bool.or_false]
  cases hc : stopWords.contains x <;> simp_all
end BriefLint
end LungSpec
