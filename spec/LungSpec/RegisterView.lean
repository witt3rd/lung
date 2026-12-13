module

public import LeanJson.Compat
public import LungSpec.SortCore
public import LungSpec.PlanState

@[expose] public section

/-! # LungSpec.RegisterView: the work register rendered deterministically from plan-layer rows (self-governance slice 0, part 3)

Pure, total projection from plan rows (`GoalRow`, `InitiativeRow`, `AskRow` — typed projections of `lung.goals`, `lung.initiatives`, `lung.asks`) to the work register as text:
deterministic, sorted (using `SortCore.sortBy`, core's `List.mergeSort`), and proved to list every initiative and every open ask.
Nothing here names a project, a host, a person or a vendor; everything is data.

Theorems (each with a non-vacuity witness):
* `render_deterministic`: permuting the input lists (when ids/slugs are distinct) produces the exact same rendered text.
* `render_lists_every_initiative`: `renderLines` contains a line for every initiative in the input, `initLines` has the exact same length, and when input slugs are distinct, `sortInitiatives` has no duplicates.
* `render_lists_every_open_ask`: `renderLines` contains a line for every open ask in the input, `openAsks` contains only open asks from the input, and when input askIds are distinct, `openAsks` has no duplicates.
-/
namespace LungSpec.RegisterView

open LungSpec.SortCore
open LungSpec.PlanState

/-- A goal row read for the register view. -/
structure GoalRow where
  slug : String
  title : String
  priority : Nat
  deriving DecidableEq, Repr

/-- An initiative row read for the register view (joined with its optional goal slug). -/
structure InitiativeRow where
  slug : String
  goalSlug : Option String
  title : String
  status : String
  nextStep : String
  waitsOn : String
  priority : Nat
  deriving DecidableEq, Repr

/-- An ask row read for the register view. -/
structure AskRow where
  askId : String
  question : String
  reasonCode : String
  status : AskStatus
  priorityRank : Nat
  deriving DecidableEq, Repr

/-- Inputs to the pure register renderer. -/
structure RegisterInputs where
  goals : List GoalRow
  initiatives : List InitiativeRow
  asks : List AskRow
  deriving DecidableEq, Repr

/-! ## Deterministic sorting -/

/-- Order goals by `(priority, slug)`. -/
def goalBefore (a b : GoalRow) : Bool :=
  decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.slug ≤ b.slug))

/-- Order initiatives by `(priority, slug)`. -/
def initBefore (a b : InitiativeRow) : Bool :=
  decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.slug ≤ b.slug))

/-- Order asks by `(priorityRank, askId)`. -/
def askBefore (a b : AskRow) : Bool :=
  decide (a.priorityRank < b.priorityRank ∨ (a.priorityRank = b.priorityRank ∧ a.askId ≤ b.askId))

theorem goalBefore_totalPre : TotalPre goalBefore where
  trans a b c hab hbc := by
    simp only [goalBefore, decide_eq_true_eq] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h h2)
    · exact Or.inl (h2 ▸ h)
    · exact Or.inl (h ▸ h2)
    · exact Or.inr ⟨h.trans h2, Std.le_trans h' h2'⟩
  total a b := by
    simp only [Bool.or_eq_true, goalBefore, decide_eq_true_eq]
    rcases Nat.lt_trichotomy a.priority b.priority with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Std.le_total (a := a.slug) (b := b.slug) with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)

theorem goalBefore_antisymm {a b : GoalRow} (h1 : goalBefore a b = true) (h2 : goalBefore b a = true) :
    a.priority = b.priority ∧ a.slug = b.slug := by
  simp only [goalBefore, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact ⟨h1, Std.le_antisymm h1' h2'⟩

theorem initBefore_totalPre : TotalPre initBefore where
  trans a b c hab hbc := by
    simp only [initBefore, decide_eq_true_eq] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h h2)
    · exact Or.inl (h2 ▸ h)
    · exact Or.inl (h ▸ h2)
    · exact Or.inr ⟨h.trans h2, Std.le_trans h' h2'⟩
  total a b := by
    simp only [Bool.or_eq_true, initBefore, decide_eq_true_eq]
    rcases Nat.lt_trichotomy a.priority b.priority with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Std.le_total (a := a.slug) (b := b.slug) with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)

theorem initBefore_antisymm {a b : InitiativeRow} (h1 : initBefore a b = true) (h2 : initBefore b a = true) :
    a.priority = b.priority ∧ a.slug = b.slug := by
  simp only [initBefore, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact ⟨h1, Std.le_antisymm h1' h2'⟩

theorem askBefore_totalPre : TotalPre askBefore where
  trans a b c hab hbc := by
    simp only [askBefore, decide_eq_true_eq] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h h2)
    · exact Or.inl (h2 ▸ h)
    · exact Or.inl (h ▸ h2)
    · exact Or.inr ⟨h.trans h2, Std.le_trans h' h2'⟩
  total a b := by
    simp only [Bool.or_eq_true, askBefore, decide_eq_true_eq]
    rcases Nat.lt_trichotomy a.priorityRank b.priorityRank with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Std.le_total (a := a.askId) (b := b.askId) with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)

theorem askBefore_antisymm {a b : AskRow} (h1 : askBefore a b = true) (h2 : askBefore b a = true) :
    a.priorityRank = b.priorityRank ∧ a.askId = b.askId := by
  simp only [askBefore, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact ⟨h1, Std.le_antisymm h1' h2'⟩

def sortGoals (gs : List GoalRow) : List GoalRow := sortBy goalBefore gs
def sortInitiatives (is : List InitiativeRow) : List InitiativeRow := sortBy initBefore is
def openAsks (asks : List AskRow) : List AskRow := sortBy askBefore (asks.filter fun a => a.status == .open)

/-! ## Line formatters -/

def formatGoalLine (g : GoalRow) : String :=
  s!"- {g.slug} (p{g.priority}): {g.title}"

def formatInitLine (i : InitiativeRow) : String :=
  let gPart := match i.goalSlug with | some g => g | none => "-"
  s!"- {i.slug} [{gPart}] {i.title} | status: {i.status} | next: {i.nextStep} | waits_on: {i.waitsOn}"

def formatAskLine (a : AskRow) : String :=
  s!"- {a.askId} ({a.reasonCode}, p{a.priorityRank}): {a.question}"

def goalLines (gs : List GoalRow) : List String :=
  (sortGoals gs).map formatGoalLine

def initLines (is : List InitiativeRow) : List String :=
  (sortInitiatives is).map formatInitLine

def askLines (asks : List AskRow) : List String :=
  (openAsks asks).map formatAskLine

/-- All lines of the rendered work register. -/
def renderLines (inp : RegisterInputs) : List String :=
  ["# Work Register", "", "## Goals"] ++
  (if inp.goals.isEmpty then ["(none)"] else goalLines inp.goals) ++
  ["", "## Initiatives"] ++
  (if inp.initiatives.isEmpty then ["(none)"] else initLines inp.initiatives) ++
  ["", "## Open Asks"] ++
  (let oa := openAsks inp.asks
   if oa.isEmpty then ["(none)"] else oa.map formatAskLine)

/-- Render the work register as deterministic, sorted text. -/
def render (inp : RegisterInputs) : String :=
  "\n".intercalate (renderLines inp)

/-! ## Theorems -/

private theorem inj_of_nodup {α : Type} {l : List α} (key : α → String) (h : (l.map key).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hk : key a = key b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · exfalso; apply h.1; rw [ha'] at hk; rw [hk]; exact List.mem_map_of_mem hb'
    · exfalso; apply h.1; rw [hb'] at hk; rw [← hk]; exact List.mem_map_of_mem ha'
    · exact ih h.2 ha' hb'

private theorem sortBy_eq_of_perm_key {α : Type} {le : α → α → Bool} (h : TotalPre le)
    (key : α → String) (anti : ∀ a b, le a b = true → le b a = true → key a = key b)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (hnd : (l₁.map key).Nodup) :
    sortBy le l₁ = sortBy le l₂ := by
  apply List.Perm.eq_of_pairwise (le := fun a b => le a b = true) _ (sortBy_sorted h l₁) (sortBy_sorted h l₂)
  · exact ((sortBy_perm le l₁).trans hp).trans (sortBy_perm le l₂).symm
  · intro a b ha hb h1 h2
    have ha' : a ∈ l₁ := (sortBy_perm le l₁).mem_iff.1 ha
    have hb' : b ∈ l₁ := hp.mem_iff.2 ((sortBy_perm le l₂).mem_iff.1 hb)
    exact inj_of_nodup key hnd ha' hb' (anti a b h1 h2)

/-- **Every initiative appears in the rendered lines, and when input slugs are distinct, each appears exactly once.** -/
theorem render_lists_every_initiative (inp : RegisterInputs) :
    (∀ i ∈ inp.initiatives, formatInitLine i ∈ renderLines inp) ∧
    (initLines inp.initiatives).length = inp.initiatives.length ∧
    ((inp.initiatives.map (·.slug)).Nodup → (sortInitiatives inp.initiatives).Nodup) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ sortInitiatives inp.initiatives := (sortBy_mem initBefore inp.initiatives i).2 hi
    have hne : ¬ inp.initiatives.isEmpty = true := by
      cases h : inp.initiatives with
      | nil => rw [h] at hi; cases hi
      | cons _ _ => simp
    unfold renderLines
    simp only [hne]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map_of_mem hmem
  · simp [initLines, sortInitiatives, sortBy_length]
  · intro hnd
    have hp : (sortInitiatives inp.initiatives).Perm inp.initiatives := sortBy_perm _ _
    have hnd_slug : ((sortInitiatives inp.initiatives).map (·.slug)).Nodup :=
      (hp.map (·.slug)).nodup_iff.2 hnd
    exact hnd_slug.of_map _ (fun _ _ hne heq => hne (by subst heq; rfl))

/-- **Every open ask appears in the rendered lines, and no non-open ask is in `openAsks`.** -/
theorem render_lists_every_open_ask (inp : RegisterInputs) :
    (∀ a ∈ inp.asks, a.status = .open → formatAskLine a ∈ renderLines inp) ∧
    (∀ a ∈ openAsks inp.asks, a.status = .open ∧ a ∈ inp.asks) ∧
    ((inp.asks.map (·.askId)).Nodup → (openAsks inp.asks).Nodup) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hopen
    have hf : a ∈ inp.asks.filter (fun x => x.status == .open) :=
      List.mem_filter.2 ⟨ha, by simp [hopen]⟩
    have hmem : a ∈ openAsks inp.asks := (sortBy_mem askBefore _ a).2 hf
    have hne : ¬ (openAsks inp.asks).isEmpty = true := by
      cases h : openAsks inp.asks with
      | nil => rw [h] at hmem; cases hmem
      | cons _ _ => simp
    unfold renderLines
    simp only [hne]
    apply List.mem_append_right
    exact List.mem_map_of_mem hmem
  · intro a ha
    have hf := (sortBy_mem askBefore _ a).1 ha
    obtain ⟨hm, hst⟩ := List.mem_filter.1 hf
    exact ⟨by simpa using hst, hm⟩
  · intro hnd
    have hsub : (inp.asks.filter (fun x => x.status == .open)).Sublist inp.asks := List.filter_sublist
    have hnd_f : ((inp.asks.filter (fun x => x.status == .open)).map (·.askId)).Nodup :=
      hnd.sublist (hsub.map _)
    have hp : (openAsks inp.asks).Perm (inp.asks.filter (fun x => x.status == .open)) := sortBy_perm _ _
    exact ((hp.map (·.askId)).nodup_iff.2 hnd_f).of_map _ (fun _ _ hne heq => hne (by subst heq; rfl))

/-- **Determinism**: permuting goals, initiatives, and asks (when keys are distinct) produces the exact same rendered text. -/
theorem render_deterministic (a b : RegisterInputs)
    (hg : a.goals.Perm b.goals) (hndg : (a.goals.map (·.slug)).Nodup)
    (hi : a.initiatives.Perm b.initiatives) (hndi : (a.initiatives.map (·.slug)).Nodup)
    (ha : a.asks.Perm b.asks) (hnda : (a.asks.map (·.askId)).Nodup) :
    render a = render b := by
  have sg : sortGoals a.goals = sortGoals b.goals :=
    sortBy_eq_of_perm_key goalBefore_totalPre (·.slug) (fun x y hx hy => (goalBefore_antisymm hx hy).2) hg hndg
  have si : sortInitiatives a.initiatives = sortInitiatives b.initiatives :=
    sortBy_eq_of_perm_key initBefore_totalPre (·.slug) (fun x y hx hy => (initBefore_antisymm hx hy).2) hi hndi
  have sa : openAsks a.asks = openAsks b.asks := by
    unfold openAsks
    have hpf : (a.asks.filter fun x => x.status == .open).Perm (b.asks.filter fun x => x.status == .open) := ha.filter _
    have hndf : ((a.asks.filter fun x => x.status == .open).map (·.askId)).Nodup :=
      hnda.sublist (List.filter_sublist.map _)
    exact sortBy_eq_of_perm_key askBefore_totalPre (·.askId) (fun x y hx hy => (askBefore_antisymm hx hy).2) hpf hndf
  have hgEmpty : a.goals.isEmpty = b.goals.isEmpty := by
    cases h1 : a.goals <;> cases h2 : b.goals
    · rfl
    · have := hg.length_eq; rw [h1, h2] at this; simp at this
    · have := hg.length_eq; rw [h1, h2] at this; simp at this
    · rfl
  have hiEmpty : a.initiatives.isEmpty = b.initiatives.isEmpty := by
    cases h1 : a.initiatives <;> cases h2 : b.initiatives
    · rfl
    · have := hi.length_eq; rw [h1, h2] at this; simp at this
    · have := hi.length_eq; rw [h1, h2] at this; simp at this
    · rfl
  unfold render renderLines goalLines initLines
  rw [sg, si, sa, hgEmpty, hiEmpty]

/-! ## Non-vacuity witnesses -/

def wG1 : GoalRow := ⟨"P0", "Fleet healthy", 0⟩
def wG2 : GoalRow := ⟨"P1", "State in DB", 1⟩
def wI1 : InitiativeRow := ⟨"I-01", some "P0", "Fleet roll", "in progress", "finish", "(none)", 0⟩
def wI2 : InitiativeRow := ⟨"I-02", none, "Housekeeping", "active", "clean", "(none)", 1⟩
def wA1 : AskRow := ⟨"A-1", "Approve?", "clarification", .open, 0⟩
def wA2 : AskRow := ⟨"A-2", "Old?", "clarification", .answered, 1⟩

def wInp : RegisterInputs := ⟨[wG2, wG1], [wI2, wI1], [wA2, wA1]⟩
def wInpRev : RegisterInputs := ⟨[wG1, wG2], [wI1, wI2], [wA1, wA2]⟩

/-- Witness for `render_deterministic`: reversed inputs render identically. -/
theorem witness_deterministic : render wInp = render wInpRev :=
  render_deterministic wInp wInpRev (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Witness for `render_lists_every_initiative`: both initiatives appear and `initLines` has length 2. -/
theorem witness_initiatives :
    formatInitLine wI1 ∈ renderLines wInp ∧
    formatInitLine wI2 ∈ renderLines wInp ∧
    (initLines wInp.initiatives).length = 2 ∧
    (sortInitiatives wInp.initiatives).Nodup := by
  refine ⟨(render_lists_every_initiative wInp).1 wI1 (by decide),
          (render_lists_every_initiative wInp).1 wI2 (by decide),
          (by simpa [wInp] using (render_lists_every_initiative wInp).2.1),
          (render_lists_every_initiative wInp).2.2 (by decide)⟩

/-- Witness for `render_lists_every_open_ask`: `wA1` (open) appears, `wA2` (answered) is excluded from `openAsks`. -/
theorem witness_open_asks :
    formatAskLine wA1 ∈ renderLines wInp ∧
    wA2 ∉ openAsks wInp.asks ∧
    (openAsks wInp.asks).Nodup := by
  refine ⟨(render_lists_every_open_ask wInp).1 wA1 (by decide) rfl,
          ?_,
          (render_lists_every_open_ask wInp).2.2 (by decide)⟩
  intro hm
  have hst := ((render_lists_every_open_ask wInp).2.1 wA2 hm).1
  cases hst


/-! ## JSON decoding for `RegisterInputs` and `Seed` (used by `lung-queue register` and `register import`) -/

open LeanJson.Compat

def strOr (j : Json) (k d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

def optStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def natOr (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with
  | .ok v => (v.getNat?).toOption.getD d
  | _ => d

def parseAskStatus : String → AskStatus
  | "open" => .open
  | "answered" => .answered
  | "changed" => .changed
  | _ => .withdrawn

def goalRowOfJson (j : Json) : Except String GoalRow := do
  let slug ← j.getObjValAs? String "slug"
  let title ← j.getObjValAs? String "title"
  let priority ← j.getObjValAs? Nat "priority"
  pure ⟨slug, title, priority⟩

def initRowOfJson (j : Json) : Except String InitiativeRow := do
  let slug ← j.getObjValAs? String "slug"
  let title ← j.getObjValAs? String "title"
  let status := strOr j "status" ""
  let nextStep := strOr j "next_step" ""
  let waitsOn := strOr j "waits_on" "(none)"
  let priority := natOr j "priority" 0
  let goalSlug := optStr j "goal_slug"
  pure ⟨slug, goalSlug, title, status, nextStep, waitsOn, priority⟩

def askRowOfJson (j : Json) : Except String AskRow := do
  let askId ← j.getObjValAs? String "ask_id"
  let question ← j.getObjValAs? String "question"
  let reasonCode := strOr j "reason_code" ""
  let status := parseAskStatus (strOr j "status" "open")
  let priorityRank := natOr j "priority_rank" 0
  pure ⟨askId, question, reasonCode, status, priorityRank⟩

def decodeRows (goalsLines initLines asksLines : List String) : Except String RegisterInputs := do
  let gs ← goalsLines.mapM fun l => Json.parse l >>= goalRowOfJson
  let is ← initLines.mapM fun l => Json.parse l >>= initRowOfJson
  let as ← asksLines.mapM fun l => Json.parse l >>= askRowOfJson
  pure ⟨gs, is, as⟩

/-- A seed goal entry (`docs/seed/register-seed.json`). -/
structure SeedGoal where
  id : String
  text : String
  priority : Nat
  deriving DecidableEq, Repr

/-- A seed initiative entry (`docs/seed/register-seed.json`). -/
structure SeedInitiative where
  id : String
  goal : Option String
  title : String
  status : String
  next : String
  waitsOn : String
  deriving DecidableEq, Repr

/-- Decoded seed document. -/
structure SeedDoc where
  version : Nat
  goals : List SeedGoal
  initiatives : List SeedInitiative
  deriving DecidableEq, Repr

def decodeSeedGoal (j : Json) : Except String SeedGoal := do
  let id ← j.getObjValAs? String "id"
  let text ← j.getObjValAs? String "text"
  let priority ← j.getObjValAs? Nat "priority"
  pure ⟨id, text, priority⟩

def decodeSeedInit (j : Json) : Except String SeedInitiative := do
  let id ← j.getObjValAs? String "id"
  let goal := optStr j "goal"
  let title ← j.getObjValAs? String "title"
  let status ← j.getObjValAs? String "status"
  let next ← j.getObjValAs? String "next"
  let waitsOn ← j.getObjValAs? String "waits_on"
  pure ⟨id, goal, title, status, next, waitsOn⟩

def decodeSeed (raw : String) : Except String SeedDoc := do
  let j ← Json.parse raw
  let version ← j.getObjValAs? Nat "version"
  if version != 1 then throw s!"unsupported seed version: {version}"
  let gArr ← j.getObjValAs? (Array Json) "goals"
  let iArr ← j.getObjValAs? (Array Json) "initiatives"
  let goals ← gArr.toList.mapM decodeSeedGoal
  let initiatives ← iArr.toList.mapM decodeSeedInit
  pure ⟨version, goals, initiatives⟩

def sqlQuote (s : String) : String :=
  "'" ++ s.replace "'" "''" ++ "'"

/-- Deterministic UUIDv5-shaped/hex-seeded UUID from a string key (for idempotent import). -/
def deterministicUuid (tag : String) : String :=
  let h := tag.hash.toNat
  let hex (n : Nat) (w : Nat) : String :=
    let ds := Nat.toDigits 16 n
    let pad := List.replicate (w - ds.length) '0'
    String.ofList (pad ++ ds.take w)
  -- 8-4-4-4-12 hex format with version 4 / variant bits
  let a := hex (h % 0xffffffff) 8
  let b := hex ((h / 17 + 0x1234) % 0xffff) 4
  let c := "4" ++ hex ((h / 31 + 0x567) % 0xfff) 3
  let d := "8" ++ hex ((h / 53 + 0x89a) % 0xfff) 3
  let e := hex ((h * 6364136223846793005 + 1442695040888963407) % 0xffffffffffff) 12
  s!"{a}-{b}-{c}-{d}-{e}"

/-- Project the seed into `RegisterInputs` (used to verify round-trip against rendered DB rows). -/
def seedToRegisterInputs (sd : SeedDoc) : RegisterInputs :=
  let gs := sd.goals.map fun g => ⟨g.id, g.text, g.priority⟩
  let is := (sd.initiatives.zipIdx 0).map fun (i, idx) =>
    ⟨i.id, i.goal, i.title, i.status, i.next, i.waitsOn, idx⟩
  ⟨gs, is, []⟩

/-- Generate an idempotent, transactional SQL script to import `SeedDoc` into `lung.goals` and `lung.initiatives`.
    If an initiative has `goal = none`, it links to a synthetic `unassigned` goal (priority 99) so `goal_id NOT NULL` is satisfied while `summary`/rendering can show `-`. -/
def seedImportSql (sd : SeedDoc) (projectId : String := "00000000-0000-7000-8000-000000000001") : String :=
  let unassignedId := deterministicUuid s!"goal:{projectId}:unassigned"
  let hasNullGoal := sd.initiatives.any (·.goal.isNone)
  let goalStmts := sd.goals.map fun g =>
    let gid := deterministicUuid s!"goal:{projectId}:{g.id}"
    s!"insert into lung.goals (goal_id, project_id, slug, title, priority) values ({sqlQuote gid}, {sqlQuote projectId}, {sqlQuote g.id}, {sqlQuote g.text}, {g.priority}) on conflict (project_id, slug) do update set title = excluded.title, priority = excluded.priority;"
  let extraGoal := if hasNullGoal then
    [s!"insert into lung.goals (goal_id, project_id, slug, title, priority) values ({sqlQuote unassignedId}, {sqlQuote projectId}, 'unassigned', 'Unassigned / Standalone', 99) on conflict (project_id, slug) do nothing;"]
  else []
  let initStmts := (sd.initiatives.zipIdx 0).map fun (i, idx) =>
    let iid := deterministicUuid s!"init:{projectId}:{i.id}"
    let gSlug := i.goal.getD "unassigned"
        let nextStepVal := "plan_items"
    let waitKind := if i.waitsOn == "(none)" then "none" else "hold"
    s!"insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, next_step_note, waiting_on_kind, waiting_on_ref, priority) values ({sqlQuote iid}, {sqlQuote projectId}, (select goal_id from lung.goals where project_id = {sqlQuote projectId} and slug = {sqlQuote gSlug}), {sqlQuote i.id}, {sqlQuote i.title}, {sqlQuote i.status}, 'active', {sqlQuote nextStepVal}, {sqlQuote i.next}, {sqlQuote waitKind}, {sqlQuote i.waitsOn}, {idx}) on conflict (project_id, slug) do update set goal_id = excluded.goal_id, title = excluded.title, summary = excluded.summary, next_step_note = excluded.next_step_note, waiting_on_kind = excluded.waiting_on_kind, waiting_on_ref = excluded.waiting_on_ref, priority = excluded.priority;"
  "\n".intercalate (["begin;"] ++ goalStmts ++ extraGoal ++ initStmts ++ ["commit;"])

example : (decodeSeedGoal (Json.mkObj [("id", Json.str "P0"), ("text", Json.str "T"), ("priority", toJson (0 : Nat))])).toOption.isSome = true := by rfl

/-! ## Canonical JSON encoding (`RegisterView.toJson`, `lung-queue register --json`) -/

def askStatusStr : AskStatus → String
  | .open => "open"
  | .answered => "answered"
  | .changed => "changed"
  | .withdrawn => "withdrawn"

def GoalRow.fields (g : GoalRow) : List (String × Json) :=
  [("slug", Json.str g.slug), ("title", Json.str g.title), ("priority", toJson g.priority)]

def GoalRow.toJson (g : GoalRow) : Json :=
  Json.mkObj g.fields

def InitiativeRow.fields (i : InitiativeRow) : List (String × Json) :=
  [ ("slug", Json.str i.slug)
  , ("goal_slug", match i.goalSlug with | some g => Json.str g | none => Json.null)
  , ("title", Json.str i.title)
  , ("status", Json.str i.status)
  , ("next_step", Json.str i.nextStep)
  , ("waits_on", Json.str i.waitsOn)
  , ("priority", toJson i.priority) ]

def InitiativeRow.toJson (i : InitiativeRow) : Json :=
  Json.mkObj i.fields

def AskRow.fields (a : AskRow) : List (String × Json) :=
  [ ("ask_id", Json.str a.askId)
  , ("question", Json.str a.question)
  , ("reason_code", Json.str a.reasonCode)
  , ("status", Json.str (askStatusStr a.status))
  , ("priority_rank", toJson a.priorityRank) ]

def AskRow.toJson (a : AskRow) : Json :=
  Json.mkObj a.fields

/-- Sorted, canonical JSON payload of the register (`goals`, `initiatives`, `open_asks`). -/
def toJsonData (inp : RegisterInputs) : Json :=
  Json.mkObj
    [ ("goals", Json.arr ((sortGoals inp.goals).map GoalRow.toJson).toArray)
    , ("initiatives", Json.arr ((sortInitiatives inp.initiatives).map InitiativeRow.toJson).toArray)
    , ("open_asks", Json.arr ((openAsks inp.asks).map AskRow.toJson).toArray) ]

/-- Gateway-envelope JSON document for `register.v1` (`docs/studies/shared-ui/gateway.md` §1). -/
def toJsonEnvelope (tenant : Option String) (project : Option String) (asOfMs : Option Nat)
    (freshness : String) (inp : RegisterInputs) : Json :=
  Json.mkObj
    [ ("view", Json.str "register.v1")
    , ("tenant", match tenant with | some t => Json.str t | none => Json.null)
    , ("project", match project with | some p => Json.str p | none => Json.null)
    , ("as_of_ms", match asOfMs with | some ms => toJson ms | none => Json.null)
    , ("freshness", Json.str freshness)
    , ("data", toJsonData inp) ]

/-- Canonical JSON document for `lung-queue register --json` (`register.v1` envelope with `freshness = "live"` and `data` containing sorted `goals`, `initiatives`, `open_asks`). -/
def toJson (inp : RegisterInputs) (tenant : Option String := none) (project : Option String := none)
    (asOfMs : Option Nat := none) (freshness : String := "live") : Json :=
  toJsonEnvelope tenant project asOfMs freshness inp

/-- Compact canonical JSON string for `lung-queue register --json`. -/
def renderJson (inp : RegisterInputs) (tenant : Option String := none) (project : Option String := none)
    (asOfMs : Option Nat := none) (freshness : String := "live") : String :=
  (toJson inp tenant project asOfMs freshness).compress

/-! ### Theorems and witnesses for canonical JSON encoding -/

theorem parseAskStatus_roundtrip (s : AskStatus) : parseAskStatus (askStatusStr s) = s := by
  cases s <;> rfl

private theorem getObjValD_of {j : Json} {k : String} {v : Json} (h : j.getObjVal? k = .ok v) : j.getObjValD k = v := by
  simp [Json.getObjValD, h, Except.toOption, Option.getD]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} (v' : α) (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v' l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i he; subst he; simp [SMap.lookup, hne]
      · simp only [SMap.lookup]
        split
        · rfl
        · exact lookup_insertEntry_ne v' hne t

private theorem foldl_insert_get?_of_mem {α : Type} :
    ∀ (l : List (String × α)) (m : SMap α) (k : String) (v : α),
    (l.map Prod.fst).Nodup → (k, v) ∈ l →
    (l.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v
  | [], _, _, _, _, hm => by simp at hm
  | (k', v') :: t, m, k, v, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.mem_cons] at hm ⊢
    rcases hm with h | hm
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hnotin : k ∉ t.map Prod.fst := hnd.1
      clear hnd
      suffices ∀ (t : List (String × α)) (m : SMap α), k ∉ t.map Prod.fst → m.get? k = some v →
          (t.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v from
        this t (m.insert k v) hnotin (SMap.get?_insert m k v)
      intro t' m' hnt hm'
      induction t' generalizing m' with
      | nil => exact hm'
      | cons p ps ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnt
        simp only [List.foldl_cons]
        apply ih _ hnt.2
        show SMap.lookup k (SMap.insertEntry p.1 p.2 m'.entries) = some v
        rw [lookup_insertEntry_ne p.2 hnt.1]
        exact hm'
    · exact foldl_insert_get?_of_mem t (m.insert k' v') k v hnd.2 hm

private theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have hg : (SMap.ofList l).get? k = some v := foldl_insert_get?_of_mem l SMap.empty k v hnd hm
  exact Json.getObjVal?_obj (SMap.ofList l) k v hg

private theorem getNat_toJson (n : Nat) : (LeanJson.Compat.toJson n).getNat? = .ok n := rfl

theorem goalRow_roundtrip (g : GoalRow) : goalRowOfJson g.toJson = .ok g := by
  have get : ∀ {k v}, (k, v) ∈ g.fields → g.toJson.getObjVal? k = .ok v :=
    fun hm => mkObj_get _ ["slug", "title", "priority"] rfl (by decide) hm
  have h1 : g.toJson.getObjValD "slug" = Json.str g.slug := getObjValD_of (get (by simp [GoalRow.fields]))
  have h2 : g.toJson.getObjValD "title" = Json.str g.title := getObjValD_of (get (by simp [GoalRow.fields]))
  have h3 : g.toJson.getObjValD "priority" = LeanJson.Compat.toJson g.priority := getObjValD_of (get (by simp [GoalRow.fields]))
  simp [goalRowOfJson, Json.getObjValAs?, fromJson?, FromJson.fromJson?, Json.getStr?, h1, h2, h3, getNat_toJson,
    bind, Except.bind, pure, Except.pure]

theorem initRow_roundtrip (i : InitiativeRow) : initRowOfJson i.toJson = .ok i := by
  have get : ∀ {k v}, (k, v) ∈ i.fields → i.toJson.getObjVal? k = .ok v :=
    fun hm => mkObj_get _ ["slug", "goal_slug", "title", "status", "next_step", "waits_on", "priority"] rfl (by decide) hm
  have h1 : i.toJson.getObjValD "slug" = Json.str i.slug := getObjValD_of (get (by simp [InitiativeRow.fields]))
  have h2 : i.toJson.getObjVal? "goal_slug" = .ok (match i.goalSlug with | some g => Json.str g | none => Json.null) :=
    get (by simp [InitiativeRow.fields])
  have h3 : i.toJson.getObjValD "title" = Json.str i.title := getObjValD_of (get (by simp [InitiativeRow.fields]))
  have h4 : i.toJson.getObjVal? "status" = .ok (Json.str i.status) := get (by simp [InitiativeRow.fields])
  have h5 : i.toJson.getObjVal? "next_step" = .ok (Json.str i.nextStep) := get (by simp [InitiativeRow.fields])
  have h6 : i.toJson.getObjVal? "waits_on" = .ok (Json.str i.waitsOn) := get (by simp [InitiativeRow.fields])
  have h7 : i.toJson.getObjVal? "priority" = .ok (LeanJson.Compat.toJson i.priority) := get (by simp [InitiativeRow.fields])
  cases hg : i.goalSlug <;>
    (simp [initRowOfJson, strOr, optStr, natOr, Json.getObjValAs?, fromJson?, FromJson.fromJson?, Json.getStr?,
      h1, h2, h3, h4, h5, h6, h7, getNat_toJson, hg, bind, Except.bind, pure, Except.pure, Except.toOption, Option.getD];
     cases i; simp_all)

theorem askRow_roundtrip (a : AskRow) : askRowOfJson a.toJson = .ok a := by
  have get : ∀ {k v}, (k, v) ∈ a.fields → a.toJson.getObjVal? k = .ok v :=
    fun hm => mkObj_get _ ["ask_id", "question", "reason_code", "status", "priority_rank"] rfl (by decide) hm
  have h1 : a.toJson.getObjValD "ask_id" = Json.str a.askId := getObjValD_of (get (by simp [AskRow.fields]))
  have h2 : a.toJson.getObjValD "question" = Json.str a.question := getObjValD_of (get (by simp [AskRow.fields]))
  have h3 : a.toJson.getObjVal? "reason_code" = .ok (Json.str a.reasonCode) := get (by simp [AskRow.fields])
  have h4 : a.toJson.getObjVal? "status" = .ok (Json.str (askStatusStr a.status)) := get (by simp [AskRow.fields])
  have h5 : a.toJson.getObjVal? "priority_rank" = .ok (LeanJson.Compat.toJson a.priorityRank) := get (by simp [AskRow.fields])
  simp [askRowOfJson, strOr, natOr, Json.getObjValAs?, fromJson?, FromJson.fromJson?, Json.getStr?,
    h1, h2, h3, h4, h5, getNat_toJson, parseAskStatus_roundtrip, bind, Except.bind, pure, Except.pure, Except.toOption, Option.getD]

/-- **Determinism of JSON encoding**: permuting goals, initiatives, and asks (when keys are distinct) produces the exact same JSON value and compact JSON string. -/
theorem toJson_deterministic (a b : RegisterInputs)
    (hg : a.goals.Perm b.goals) (hndg : (a.goals.map (·.slug)).Nodup)
    (hi : a.initiatives.Perm b.initiatives) (hndi : (a.initiatives.map (·.slug)).Nodup)
    (ha : a.asks.Perm b.asks) (hnda : (a.asks.map (·.askId)).Nodup)
    (tenant project : Option String) (asOfMs : Option Nat) (freshness : String) :
    toJson a tenant project asOfMs freshness = toJson b tenant project asOfMs freshness ∧
    renderJson a tenant project asOfMs freshness = renderJson b tenant project asOfMs freshness := by
  have sg : sortGoals a.goals = sortGoals b.goals :=
    sortBy_eq_of_perm_key goalBefore_totalPre (·.slug) (fun x y hx hy => (goalBefore_antisymm hx hy).2) hg hndg
  have si : sortInitiatives a.initiatives = sortInitiatives b.initiatives :=
    sortBy_eq_of_perm_key initBefore_totalPre (·.slug) (fun x y hx hy => (initBefore_antisymm hx hy).2) hi hndi
  have sa : openAsks a.asks = openAsks b.asks := by
    unfold openAsks
    have hpf : (a.asks.filter fun x => x.status == .open).Perm (b.asks.filter fun x => x.status == .open) := ha.filter _
    have hndf : ((a.asks.filter fun x => x.status == .open).map (·.askId)).Nodup :=
      hnda.sublist (List.filter_sublist.map _)
    exact sortBy_eq_of_perm_key askBefore_totalPre (·.askId) (fun x y hx hy => (askBefore_antisymm hx hy).2) hpf hndf
  have hdata : toJsonData a = toJsonData b := by
    unfold toJsonData
    rw [sg, si, sa]
  constructor
  · unfold toJson toJsonEnvelope; rw [hdata]
  · unfold renderJson toJson toJsonEnvelope; rw [hdata]

/-- **Structural completeness of `toJsonData`**: `data` carries `goals`, `initiatives`, and `open_asks` arrays of exact lengths and encoded rows. -/
theorem toJsonData_complete (inp : RegisterInputs) :
    (toJsonData inp).getObjVal? "goals" = .ok (Json.arr ((sortGoals inp.goals).map GoalRow.toJson).toArray) ∧
    (toJsonData inp).getObjVal? "initiatives" = .ok (Json.arr ((sortInitiatives inp.initiatives).map InitiativeRow.toJson).toArray) ∧
    (toJsonData inp).getObjVal? "open_asks" = .ok (Json.arr ((openAsks inp.asks).map AskRow.toJson).toArray) ∧
    ((sortGoals inp.goals).map GoalRow.toJson).length = inp.goals.length ∧
    ((sortInitiatives inp.initiatives).map InitiativeRow.toJson).length = inp.initiatives.length ∧
    (∀ a ∈ inp.asks, a.status = .open → a.toJson ∈ (openAsks inp.asks).map AskRow.toJson) := by
  have get : ∀ {k v}, (k, v) ∈ [("goals", Json.arr ((sortGoals inp.goals).map GoalRow.toJson).toArray),
      ("initiatives", Json.arr ((sortInitiatives inp.initiatives).map InitiativeRow.toJson).toArray),
      ("open_asks", Json.arr ((openAsks inp.asks).map AskRow.toJson).toArray)] →
      (toJsonData inp).getObjVal? k = .ok v :=
    fun hm => mkObj_get _ ["goals", "initiatives", "open_asks"] rfl (by decide) hm
  refine ⟨get (by simp), get (by simp), get (by simp), ?_, ?_, ?_⟩
  · simp [sortGoals, sortBy_length]
  · simp [sortInitiatives, sortBy_length]
  · intro a ha hopen
    have hf : a ∈ inp.asks.filter (fun x => x.status == .open) :=
      List.mem_filter.2 ⟨ha, by simp [hopen]⟩
    exact List.mem_map_of_mem ((sortBy_mem askBefore _ a).2 hf)

/-- Non-vacuity witnesses for round-trip, determinism, and structural completeness. -/
theorem witness_goalRow_roundtrip : goalRowOfJson wG1.toJson = .ok wG1 := goalRow_roundtrip wG1
theorem witness_initRow_roundtrip : initRowOfJson wI1.toJson = .ok wI1 ∧ initRowOfJson wI2.toJson = .ok wI2 :=
  ⟨initRow_roundtrip wI1, initRow_roundtrip wI2⟩
theorem witness_askRow_roundtrip : askRowOfJson wA1.toJson = .ok wA1 ∧ askRowOfJson wA2.toJson = .ok wA2 :=
  ⟨askRow_roundtrip wA1, askRow_roundtrip wA2⟩
theorem witness_toJson_deterministic :
    toJson wInp = toJson wInpRev ∧ renderJson wInp = renderJson wInpRev :=
  toJson_deterministic wInp wInpRev (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) none none none "live"
theorem witness_toJson_envelope :
    (toJson wInp).getObjVal? "view" = .ok (Json.str "register.v1") ∧
    (toJson wInp).getObjVal? "freshness" = .ok (Json.str "live") ∧
    (toJson wInp).getObjVal? "data" = .ok (toJsonData wInp) := by
  have get : ∀ {k v}, (k, v) ∈ [("view", Json.str "register.v1"), ("tenant", Json.null), ("project", Json.null),
      ("as_of_ms", Json.null), ("freshness", Json.str "live"), ("data", toJsonData wInp)] →
      (toJson wInp).getObjVal? k = .ok v :=
    fun hm => mkObj_get _ ["view", "tenant", "project", "as_of_ms", "freshness", "data"] rfl (by decide) hm
  exact ⟨get (by simp), get (by simp), get (by simp)⟩

end LungSpec.RegisterView

end
