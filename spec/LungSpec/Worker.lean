import Init
/-! # LungSpec.Worker: the lifecycle of a `Worker.Run` as pure data
A `Worker.Run` (decision 0024) holds a queue item, a lease and a worktree: `Stage` is where a run can be, `step a b` is
`true` exactly for an allowed move, and a trace is valid when it starts at `claimed` and each consecutive pair is a
`step`. A lost lease (`claimed`, `prepared`, `running`, `wrapUp`, `checking`) goes straight to `cleaned`, nothing
reported. What decides when to move is `LungSpec.Deadline`'s `Limit.phase` (`run`, `wrapUp`, `stop`); no `impl/`
module imports this one. -/

namespace LungSpec
namespace Worker

/-- Where a run can be: `claimed` (ours), `prepared` (worktree exists), `running` (the agent has it), `wrapUp` (it may
say what it did), `killed` (grace spent, evidence kept), `checking` (finish check), `landing` (the lander), `reported`
(one typed outcome), `cleaned` (destroyed). -/
inductive Stage where
  | claimed | prepared | running | wrapUp | killed | checking | landing | reported | cleaned
  deriving DecidableEq, Repr

/-- **The allowed move**: the forward moves, `killed → reported`, and the lost-lease exits to `cleaned`. -/
def step (a b : Stage) : Bool :=
  match a, b with
  | .claimed, .prepared | .prepared, .running | .running, .wrapUp | .running, .checking => true
  | .wrapUp, .checking | .wrapUp, .killed | .killed, .reported | .checking, .landing => true
  | .checking, .reported | .landing, .reported | .reported, .cleaned => true
  | .claimed, .cleaned | .prepared, .cleaned | .running, .cleaned | .wrapUp, .cleaned => true
  | .checking, .cleaned => true
  | _, _ => false

/-- Every consecutive pair of a trace is a `step`; `valid` starts the trace at `claimed`. -/
def pairs : List Stage → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => step a b && pairs (b :: r)

def valid (t : List Stage) : Bool :=
  match t with
  | [] => false
  | .claimed :: r => pairs (.claimed :: r)
  | _ => false

/-- **`cleaned` is terminal**: no step leaves it. -/
theorem cleaned_terminal (b : Stage) : step .cleaned b = false := by cases b <;> rfl
theorem pairs_def (a b : Stage) (r : List Stage) : pairs (a :: b :: r) = (step a b && pairs (b :: r)) := rfl
theorem pairs_step {a b : Stage} {r : List Stage} (h : pairs (a :: b :: r) = true) : step a b = true := by
  rw [pairs_def] at h; simpa using (Bool.and_eq_true .. ▸ h).1
theorem pairs_tail {a b : Stage} {r : List Stage} (h : pairs (a :: b :: r) = true) : pairs (b :: r) = true := by
  rw [pairs_def] at h; simpa using (Bool.and_eq_true .. ▸ h).2
theorem pairs_cons_tail {a : Stage} {t : List Stage} (h : pairs (a :: t) = true) : pairs t = true := by
  rcases t with _ | ⟨b, r⟩
  · rfl
  · exact pairs_tail h
/-- A suffix of a run is a run; and `claimed` is first, so what precedes a later element is not empty. -/
theorem pairs_append_suffix {s₁ s₂ : List Stage} (h : pairs (s₁ ++ s₂) = true) : pairs s₂ = true := by
  induction s₁ with
  | nil => simpa using h
  | cons a s₁ ih => exact ih (pairs_cons_tail h)
theorem valid_pairs {t : List Stage} (h : valid t = true) : pairs t = true := by
  cases t with
  | nil => simp [valid] at h
  | cons a r => cases a <;> simp only [valid] at h ⊢ <;> simp_all
theorem pre_ne_nil {s₁ s₂ : List Stage} {e : Stage} (h : valid (s₁ ++ e :: s₂) = true) (he : e ≠ .claimed) :
    s₁ ≠ [] := by
  rintro rfl; cases e <;> simp [valid] at h he
theorem pre_step {s₁ s₂ : List Stage} {e : Stage} (h : pairs (s₁ ++ e :: s₂) = true) (hs : s₁ ≠ []) :
    ∃ s' p, s₁ = s' ++ [p] ∧ step p e = true := by
  induction s₁ with
  | nil => exact absurd rfl hs
  | cons a r ih =>
    rcases r with _ | ⟨b, r⟩
    · exact ⟨[], a, rfl, pairs_step h⟩
    · obtain ⟨s', p, hp, hstep⟩ := ih (by simpa using pairs_cons_tail h) (by simp)
      exact ⟨a :: s', p, by rw [hp]; rfl, hstep⟩

/-- Only `wrapUp` steps into `killed`; only `checking` into `landing`; `reported` from `killed`, `checking`, `landing`. -/
theorem step_pre_killed {a : Stage} (h : step a .killed = true) : a = .wrapUp := by cases a <;> simp [step] at h ⊢
theorem step_pre_landing {a : Stage} (h : step a .landing = true) : a = .checking := by cases a <;> simp [step] at h ⊢
theorem step_pre_reported {a : Stage} (h : step a .reported = true) :
    a = .killed ∨ a = .checking ∨ a = .landing := by
  cases a <;> simp [step] at h <;> simp
/-- Nothing follows `cleaned`; and after `reported` comes at most the closing `cleaned`. -/
theorem pairs_after_cleaned {t : List Stage} (h : pairs (.cleaned :: t) = true) : t = [] := by
  rcases t with _ | ⟨x, r⟩
  · rfl
  · exact absurd (pairs_step h) (by simp [cleaned_terminal])
theorem pairs_after_reported {t : List Stage} (h : pairs (.reported :: t) = true) :
    t = [] ∨ t = [.cleaned] := by
  rcases t with _ | ⟨x, r⟩
  · exact Or.inl rfl
  · have hs : step .reported x = true := pairs_step h
    have hx : x = .cleaned := by cases x <;> simp [step] at hs ⊢
    rcases r with _ | ⟨y, r⟩
    · exact Or.inr (by rw [hx])
    · rw [hx] at h; exact absurd (pairs_step (pairs_tail h)) (by simp [cleaned_terminal])

/-- **`cleaned` is last**, so it occurs at most once: nothing follows it in a valid trace. -/
theorem cleaned_last {t s₁ s₂ : List Stage} (h : valid t = true) (hT : t = s₁ ++ .cleaned :: s₂) :
    s₂ = [] := by
  rw [hT] at h
  rcases s₂ with _ | ⟨x, r⟩
  · rfl
  · have h3 := pairs_after_cleaned (pairs_append_suffix (valid_pairs h)); simp at h3
/-- **`cleaned` occurs at most once** (it is only ever last). -/
theorem cleaned_once {t s₁ s₂ s₃ : List Stage} (h : valid t = true)
    (hT : t = s₁ ++ .cleaned :: s₂ ++ .cleaned :: s₃) : False := by
  have h2 : s₂ ++ .cleaned :: s₃ = [] := cleaned_last h (s₁ := s₁) (by rw [hT]; simp); simp at h2
/-- **`wrapUp` comes before any kill**: every `killed` in a valid trace is preceded by `wrapUp`. -/
theorem wrapUp_before_killed {t s₁ s₂ : List Stage} (h : valid t = true) (hT : t = s₁ ++ .killed :: s₂) :
    ∃ s', s₁ = s' ++ [.wrapUp] := by
  rw [hT] at h
  obtain ⟨s', p, hp, hstep⟩ := pre_step (valid_pairs h) (pre_ne_nil h (by simp))
  exact ⟨s', by rw [hp, step_pre_killed hstep]⟩
/-- **`reported` occurs at most once**: nothing reported follows a reported. -/
theorem reported_once {t s₁ s₂ : List Stage} (h : valid t = true) (hT : t = s₁ ++ .reported :: s₂) :
    .reported ∉ s₂ := by
  rw [hT] at h
  rcases pairs_after_reported (pairs_append_suffix (valid_pairs h)) with h2 | h2 <;> rw [h2] <;> simp
/-- **What is reported was checked or killed first**: a `reported` is preceded by `checking` or `killed`. -/
theorem checked_or_killed_before_reported {t s₁ s₂ : List Stage} (h : valid t = true)
    (hT : t = s₁ ++ .reported :: s₂) : .checking ∈ s₁ ∨ .killed ∈ s₁ := by
  rw [hT] at h
  rcases pre_step (valid_pairs h) (pre_ne_nil h (by simp)) with ⟨s', p, hp, hstep⟩
  rcases step_pre_reported hstep with rfl | rfl | rfl
  · exact Or.inr (by rw [hp]; simp)
  · exact Or.inl (by rw [hp]; simp)
  · have h2 : valid (s' ++ .landing :: .reported :: s₂) = true := by rw [hp] at h; simpa using h
    obtain ⟨s'', q, hq, hqstep⟩ := pre_step (valid_pairs h2) (pre_ne_nil h2 (by simp))
    exact Or.inl (by rw [hp, hq, step_pre_landing hqstep]; simp)

end Worker
end LungSpec
