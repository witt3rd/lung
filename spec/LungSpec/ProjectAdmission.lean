import LeanJson.Compat
import LungSpec.PlanState
/-! # LungSpec.ProjectAdmission: correct-by-construction project orientation (framework invariant)

Every project in the application framework is oriented by construction:
`Problem Statement -> Goals -> Initiatives/Strategies -> Causal Chains` (`restsOn` / `unlocks`).
There is no `AdmittedProject` without:
1. a non-empty `problemStatement`,
2. at least one `Goal` with non-empty `slug`, `title`, and `metric` belonging to that project,
3. every `Initiative` belonging to that project and referencing a valid `Goal` in that project, and
4. typed `CausalLink`s (`restsOn` / `unlocks`) with no self-dependencies and no cycles.

`admitProject` fails closed with a typed `AdmissionRefusal` if any requirement is missing or unlinked.
Uses `LeanJson.Compat` (never `Lean.Data.Json`). Generic: no project, host, person, or vendor is named. -/
namespace LungSpec.ProjectAdmission
open LeanJson.Compat
open LungSpec.PlanState

/-- Typed causal relationship kind between project elements. -/
inductive CausalKind where
  | restsOn
  | unlocks
  deriving DecidableEq, Repr

def CausalKind.toString : CausalKind → String
  | .restsOn => "rests_on"
  | .unlocks => "unlocks"

def CausalKind.ofString? : String → Option CausalKind
  | "rests_on" => some .restsOn
  | "unlocks" => some .unlocks
  | _ => none

/-- Directed typed causal link (`fromId` rests on or unlocks `toId`). -/
structure CausalLink where
  fromId : String
  toId : String
  kind : CausalKind
  deriving DecidableEq, Repr

def CausalLink.toJson (l : CausalLink) : Json :=
  Json.mkObj
    [ ("from_id", .str l.fromId)
    , ("to_id", .str l.toId)
    , ("kind", .str l.kind.toString) ]

def CausalLink.ofJson (j : Json) : Except String CausalLink := do
  let fromId ← j.getObjValAs? String "from_id"
  let toId ← j.getObjValAs? String "to_id"
  let kindStr ← j.getObjValAs? String "kind"
  let kind ← match CausalKind.ofString? kindStr with
    | some k => pure k
    | none => throw s!"unknown causal kind: {kindStr}"
  pure { fromId, toId, kind }

/-- Map causal links to `PlanState.ItemDep` edges to reuse verified cycle detection. -/
def toDeps (links : List CausalLink) : List ItemDep :=
  links.map fun l => ⟨l.fromId, l.toId⟩

/-- Acyclicity of a project's causal chain. -/
def CausalAcyclic (links : List CausalLink) : Prop :=
  PlanState.Acyclic (toDeps links)

/-- Unvalidated project orientation draft submitted for admission. -/
structure ProjectDraft where
  projectId : String
  problemStatement : String
  goals : List Goal
  initiatives : List Initiative
  causalLinks : List CausalLink
  deriving DecidableEq, Repr

/-- Validated orientation payload carried by every admitted project. -/
structure ProjectOrientation where
  problemStatement : String
  goals : List Goal
  initiatives : List Initiative
  causalLinks : List CausalLink
  deriving DecidableEq, Repr

def ProjectOrientation.toJson (o : ProjectOrientation) : Json :=
  Json.mkObj
    [ ("problem_statement", .str o.problemStatement)
    , ("goal_count", Json.num o.goals.length)
    , ("initiative_count", Json.num o.initiatives.length)
    , ("causal_links", Json.arr (o.causalLinks.map CausalLink.toJson).toArray) ]

/-- Typed refusals for project admission (fail-closed). -/
inductive AdmissionRefusal where
  | emptyProblemStatement
  | noGoals
  | invalidGoal (goalId : String)
  | goalProjectMismatch (goalId projectId : String)
  | orphanInitiative (initiativeId goalId : String)
  | initiativeProjectMismatch (initiativeId projectId : String)
  | selfCausalLink (nodeId : String)
  | causalCycle (link : CausalLink)
  deriving DecidableEq, Repr

/-- Pure, kernel-reducible check that a string has at least one non-whitespace character. -/
def nonEmptyText (s : String) : Bool :=
  s.toList.any fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r'

/-- Correct-by-construction admitted project: cannot exist without full orientation. -/
structure AdmittedProject where
  projectId : String
  orientation : ProjectOrientation
  problemNonEmpty : nonEmptyText orientation.problemStatement = true
  goalsNonEmpty : orientation.goals ≠ []
  goalsValid : ∀ g ∈ orientation.goals,
    g.projectId = projectId ∧
    nonEmptyText g.slug = true ∧
    nonEmptyText g.title = true ∧
    nonEmptyText g.metric = true
  initiativesLinked : ∀ i ∈ orientation.initiatives,
    i.projectId = projectId ∧ ∃ g ∈ orientation.goals, g.goalId = i.goalId
  causalNoSelf : ∀ l ∈ orientation.causalLinks, l.fromId ≠ l.toId
  causalAcyclic : CausalAcyclic orientation.causalLinks

def validateGoals (pid : String) : List Goal → Except AdmissionRefusal Unit
  | [] => .ok ()
  | g :: rest =>
    if g.projectId != pid then .error (.goalProjectMismatch g.goalId g.projectId)
    else if !nonEmptyText g.slug || !nonEmptyText g.title || !nonEmptyText g.metric then
      .error (.invalidGoal g.goalId)
    else validateGoals pid rest

private theorem validateGoals_sound {pid : String} {gs : List Goal}
    (h : validateGoals pid gs = .ok ()) :
    ∀ g ∈ gs, g.projectId = pid ∧
      nonEmptyText g.slug = true ∧
      nonEmptyText g.title = true ∧
      nonEmptyText g.metric = true := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons g rest ih =>
    unfold validateGoals at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hpid hfields
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · have hpid : x.projectId = pid := Decidable.byContradiction fun hne => hpid (bne_iff_ne.mpr hne)
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hfields
          exact ⟨hpid,
            by cases h1 : nonEmptyText x.slug <;> simp_all,
            by cases h1 : nonEmptyText x.title <;> simp_all,
            by cases h1 : nonEmptyText x.metric <;> simp_all⟩
        · exact ih h x hx

def validateInitiatives (pid : String) (gs : List Goal) :
    List Initiative → Except AdmissionRefusal Unit
  | [] => .ok ()
  | i :: rest =>
    if i.projectId != pid then .error (.initiativeProjectMismatch i.initiativeId i.projectId)
    else match gs.find? (fun g => g.goalId == i.goalId) with
      | none => .error (.orphanInitiative i.initiativeId i.goalId)
      | some _ => validateInitiatives pid gs rest

private theorem validateInitiatives_sound {pid : String} {gs : List Goal} {is : List Initiative}
    (h : validateInitiatives pid gs is = .ok ()) :
    ∀ i ∈ is, i.projectId = pid ∧ ∃ g ∈ gs, g.goalId = i.goalId := by
  induction is with
  | nil => intro i hi; cases hi
  | cons i rest ih =>
    unfold validateInitiatives at h
    split at h
    · cases h
    · cases hf : gs.find? (fun g => g.goalId == i.goalId) with
      | none => simp [hf] at h
      | some g =>
        simp only [hf] at h
        rename_i hpid
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · have hpid : x.projectId = pid := Decidable.byContradiction fun hne => hpid (bne_iff_ne.mpr hne)
          have hg := List.find?_some hf
          simp only [beq_iff_eq] at hg
          exact ⟨hpid, g, List.mem_of_find?_eq_some hf, hg⟩
        · exact ih h x hx

def validateCausal : List CausalLink → Except AdmissionRefusal (List CausalLink)
  | [] => .ok []
  | l :: rest => do
    let acc ← validateCausal rest
    if l.fromId == l.toId then
      .error (.selfCausalLink l.fromId)
    else if canReach (toDeps acc) l.toId l.fromId then
      .error (.causalCycle l)
    else
      .ok (l :: acc)

private theorem validateCausal_eq_id : ∀ (links acc : List CausalLink),
    validateCausal links = .ok acc → acc = links := by
  intro links
  induction links with
  | nil =>
    intro acc h
    unfold validateCausal at h
    cases h; rfl
  | cons l rest ih =>
    intro acc h
    unfold validateCausal at h
    cases hr : validateCausal rest with
    | error r => simp [hr, Bind.bind, Except.bind] at h
    | ok acc0 =>
      simp only [hr, Bind.bind, Except.bind] at h
      have heq := ih acc0 hr
      rw [heq] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

private theorem validateCausal_sound : ∀ (links : List CausalLink),
    validateCausal links = .ok links →
    (∀ l ∈ links, l.fromId ≠ l.toId) ∧ CausalAcyclic links := by
  intro links
  induction links with
  | nil =>
    intro _
    refine ⟨fun _ h => False.elim (List.not_mem_nil h), fun x hp => ?_⟩
    have path_nil : ∀ {a b : String}, Path [] a b → False := by
      intro a b h
      cases h with
      | single hd => exact List.not_mem_nil hd
      | step hd _ => exact List.not_mem_nil hd
    exact path_nil hp
  | cons l rest ih =>
    intro h
    unfold validateCausal at h
    cases hr : validateCausal rest with
    | error r => simp [hr, Bind.bind, Except.bind] at h
    | ok acc0 =>
      simp only [hr, Bind.bind, Except.bind] at h
      have heq := validateCausal_eq_id rest acc0 hr
      have ⟨hrestSelf, hrestAcyc⟩ := ih (heq ▸ hr)
      rw [heq] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hself hcyc
          have hne : l.fromId ≠ l.toId := by simpa using hself
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hne
            · exact hrestSelf x hx
          · unfold CausalAcyclic toDeps
            simp only [List.map_cons]
            apply acyclic_cons hrestAcyc hne
            intro hp
            have hcr := canReach_of_path (toDeps rest) hp
            simp [hcr] at hcyc

/-- Fail-closed project admission: refuses any draft missing problem statement, goals, goal linkage, or acyclic causal chains. -/
def admitProject (d : ProjectDraft) : Except AdmissionRefusal AdmittedProject :=
  if hprob : nonEmptyText d.problemStatement = false then
    .error .emptyProblemStatement
  else if hgs : d.goals.isEmpty then
    .error .noGoals
  else
    match hgv : validateGoals d.projectId d.goals with
    | .error r => .error r
    | .ok () =>
      match hiv : validateInitiatives d.projectId d.goals d.initiatives with
      | .error r => .error r
      | .ok () =>
        match hc : validateCausal d.causalLinks with
        | .error r => .error r
        | .ok acc =>
          have hprob' : nonEmptyText d.problemStatement = true := by
            cases h1 : nonEmptyText d.problemStatement <;> simp_all
          have hgs' : d.goals ≠ [] := by
            intro hnil; simp [hnil] at hgs
          have heq : acc = d.causalLinks := validateCausal_eq_id d.causalLinks acc hc
          have hc' : validateCausal d.causalLinks = .ok d.causalLinks := heq ▸ hc
          have ⟨hnoSelf, hacyc⟩ := validateCausal_sound d.causalLinks hc'
          .ok {
            projectId := d.projectId
            orientation := {
              problemStatement := d.problemStatement
              goals := d.goals
              initiatives := d.initiatives
              causalLinks := d.causalLinks
            }
            problemNonEmpty := hprob'
            goalsNonEmpty := hgs'
            goalsValid := validateGoals_sound hgv
            initiativesLinked := validateInitiatives_sound hiv
            causalNoSelf := hnoSelf
            causalAcyclic := hacyc
          }

/-! ## Theorems -/

/-- **A project with no problem statement is refused.** -/
theorem admit_refuses_empty_problem (d : ProjectDraft)
    (h : nonEmptyText d.problemStatement = false) :
    admitProject d = .error .emptyProblemStatement := by
  simp [admitProject, h]

/-- **A project with zero goals is refused** (given a non-empty problem statement). -/
theorem admit_refuses_no_goals (d : ProjectDraft)
    (hprob : nonEmptyText d.problemStatement = true)
    (hgoals : d.goals = []) :
    admitProject d = .error .noGoals := by
  unfold admitProject
  simp [hprob, hgoals]

/-- **An initiative referencing an unknown goal is refused.** -/
theorem admit_refuses_orphan_initiative (pid prob : String) (g : Goal) (gs : List Goal) (i : Initiative)
    (hprob : nonEmptyText prob = true)
    (hg : validateGoals pid (g :: gs) = .ok ())
    (hipid : i.projectId = pid)
    (horphan : (g :: gs).find? (fun x => x.goalId == i.goalId) = none) :
    admitProject ⟨pid, prob, g :: gs, [i], []⟩ = .error (.orphanInitiative i.initiativeId i.goalId) := by
  have hi : validateInitiatives pid (g :: gs) [i] = .error (.orphanInitiative i.initiativeId i.goalId) := by
    simp [validateInitiatives, hipid, horphan]
  unfold admitProject
  simp only [hprob, Bool.true_eq_false, ↓reduceDIte, List.isEmpty_cons, Bool.false_eq_true]
  split
  · rename_i r heq; rw [hg] at heq; cases heq
  · split
    · rename_i r heq; rw [hi] at heq; cases heq; rfl
    · rename_i heq; rw [hi] at heq; cases heq

/-- **Every admitted project carries a non-empty problem statement and at least one goal.** -/
theorem admit_valid_has_orientation (d : ProjectDraft) (p : AdmittedProject)
    (_h : admitProject d = .ok p) :
    nonEmptyText p.orientation.problemStatement = true ∧
    p.orientation.goals ≠ [] ∧
    (∀ i ∈ p.orientation.initiatives, i.projectId = p.projectId ∧ ∃ g ∈ p.orientation.goals, g.goalId = i.goalId) ∧
    CausalAcyclic p.orientation.causalLinks :=
  ⟨p.problemNonEmpty, p.goalsNonEmpty, p.initiativesLinked, p.causalAcyclic⟩

/-! ## Non-vacuity witnesses -/

def wGoal : Goal := ⟨"g1", "proj-1", "reliability", "Zero dropped messages", "drop_rate", some 0, 1, "q1"⟩
def wInit : Initiative := ⟨"i1", "proj-1", "g1", "durable-queue", "Durable queue", .proposed, .planItems, .none, "", none, [], 1, 1⟩
def wOrphanInit : Initiative := ⟨"i-orphan", "proj-1", "g-missing", "orphan", "Orphan", .proposed, .planItems, .none, "", none, [], 1, 1⟩
def wLink : CausalLink := ⟨"i1", "g1", .unlocks⟩
def wValidDraft : ProjectDraft := ⟨"proj-1", "Eliminate message loss under failover", [wGoal], [wInit], [wLink]⟩

/-- Non-vacuity witness for `admit_refuses_empty_problem`. -/
theorem witness_empty_problem :
    admitProject { wValidDraft with problemStatement := "   " } = .error .emptyProblemStatement := by
  exact admit_refuses_empty_problem _ rfl

/-- Non-vacuity witness for `admit_refuses_no_goals`. -/
theorem witness_no_goals :
    admitProject { wValidDraft with goals := [] } = .error .noGoals := by
  exact admit_refuses_no_goals _ rfl rfl

/-- Non-vacuity witness for `admit_refuses_orphan_initiative`. -/
theorem witness_orphan_initiative :
    admitProject ⟨"proj-1", "Eliminate message loss under failover", [wGoal], [wOrphanInit], []⟩ =
      .error (.orphanInitiative "i-orphan" "g-missing") := by
  exact admit_refuses_orphan_initiative "proj-1" "Eliminate message loss under failover" wGoal [] wOrphanInit
    rfl rfl rfl rfl

private theorem admit_wValidDraft : ∃ p, admitProject wValidDraft = .ok p := by
  unfold admitProject
  have h1 : nonEmptyText wValidDraft.problemStatement = true := rfl
  have h2 : wValidDraft.goals.isEmpty = false := rfl
  have h3 : validateGoals wValidDraft.projectId wValidDraft.goals = .ok () := rfl
  have h4 : validateInitiatives wValidDraft.projectId wValidDraft.goals wValidDraft.initiatives = .ok () := rfl
  have h5 : validateCausal wValidDraft.causalLinks = .ok wValidDraft.causalLinks := rfl
  simp only [h1, Bool.true_eq_false, ↓reduceDIte, h2, Bool.false_eq_true]
  split
  · rename_i r heq; rw [h3] at heq; cases heq
  · split
    · rename_i r heq; rw [h4] at heq; cases heq
    · split
      · rename_i r heq; rw [h5] at heq; cases heq
      · exact ⟨_, rfl⟩

private theorem admit_cycleDraft :
    admitProject { wValidDraft with causalLinks := [⟨"i1", "g1", .unlocks⟩, ⟨"g1", "i1", .restsOn⟩] } =
      .error (.causalCycle ⟨"i1", "g1", .unlocks⟩) := by
  unfold admitProject
  have h1 : nonEmptyText wValidDraft.problemStatement = true := rfl
  have h2 : wValidDraft.goals.isEmpty = false := rfl
  have h3 : validateGoals wValidDraft.projectId wValidDraft.goals = .ok () := rfl
  have h4 : validateInitiatives wValidDraft.projectId wValidDraft.goals wValidDraft.initiatives = .ok () := rfl
  have h5 : validateCausal [⟨"i1", "g1", .unlocks⟩, ⟨"g1", "i1", .restsOn⟩] =
      .error (.causalCycle ⟨"i1", "g1", .unlocks⟩) := rfl
  simp only [h1, Bool.true_eq_false, ↓reduceDIte, h2, Bool.false_eq_true]
  split
  · rename_i r heq; rw [h3] at heq; cases heq
  · split
    · rename_i r heq; rw [h4] at heq; cases heq
    · split
      · rename_i r heq; rw [h5] at heq; cases heq; rfl
      · rename_i heq; rw [h5] at heq; cases heq

/-- Non-vacuity witness for `admit_valid_has_orientation` (plus cycle refusal). -/
theorem witness_valid_and_cycle :
    (∃ p, admitProject wValidDraft = .ok p ∧
      nonEmptyText p.orientation.problemStatement = true ∧
      p.orientation.goals ≠ []) ∧
    admitProject { wValidDraft with causalLinks := [⟨"i1", "g1", .unlocks⟩, ⟨"g1", "i1", .restsOn⟩] } =
      .error (.causalCycle ⟨"i1", "g1", .unlocks⟩) := by
  obtain ⟨p, hp⟩ := admit_wValidDraft
  exact ⟨⟨p, hp, p.problemNonEmpty, p.goalsNonEmpty⟩, admit_cycleDraft⟩

end LungSpec.ProjectAdmission
