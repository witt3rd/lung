import LungSpec.Jail
/-! # The instructions a workspace gives its agent: which files, in which order, which skill wins, what the text says

The agent's system text carries the `AGENTS.md` files along the path from the filesystem root down to the workspace and the skills found along the same
path (the Agent Skills convention). Which files those are, in what order, how a skill's `SKILL.md` frontmatter is read, which skill keeps a name that two
directories claim, and the exact text appended to the system prompt used to be decided inside `Lung.Instructions`, around its directory reads. They are decided here;
the handler lists directories and reads files.

What is proved (all weak on purpose: they rule out the failures that matter, they do not say the text is wise):

* **Order**: the path chain is outermost first, each directory the parent of the next, and ends at the workspace (`pathChain_chained`, `pathChain_last`); a
  path deeper than 64 directories loses its outermost ones (`pathChain_length_le`: the fuel the old code had, kept). The `AGENTS.md` candidates and the skill
  roots follow that order (`agentCandidates`, `skillRoots`), so the more specific text comes last and wins where they differ.
* **A skill is read or refused, never half-read**: `parseFrontmatter` is total, and what it returns has a non-empty name and a non-empty description
  (`parseFrontmatter_ne_empty`); it needs the opening fence (`parseFrontmatter_fenced`).
* **Closest wins**: a skill found closer to the workspace replaces any outer skill of the same name (`addSkill_closest_wins`), the others are kept
  (`addSkill_keeps`), and the skills the agent is told about have distinct names (`stack_nodup`); no name that was found is lost (`stack_names`).
* **A skill's name is a safe path component or the skill is refused** (`vet`, `vet_safe`, `vet_partition`, `stack_vet_safe`): the name is repo-controlled
  text and becomes a mount target under `/tmp/skills` in the jail (`LungSpec.Jail.safeComponent`: non-empty, no `/`, no NUL, not `.` or `..`). A skill whose
  name fails is not mounted and not listed; it is REFUSED, typed (`SkillRefusal`), and named in the system text (`refusedBlock`), which is journaled: nothing
  is rewritten into a safe name and nothing is dropped silently. The jail drops it again (`LungSpec.Jail.skill_target_inside`, `unsafe_name_refused`).
* **Nothing is invented**: with no `AGENTS.md` and no skills the text is empty (`render_empty`); the text names every skill it was given, in the order given
  (`skillLines`).

What is not proved: that a frontmatter means what its author meant (YAML is not parsed, only the forms the skills in use take, kept byte for byte by the
golden suite).
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.Instructions

structure Skill where
  name        : String
  description : String
  dir         : System.FilePath     -- the real directory (symlinks resolved)
  mount       : String              -- where it appears inside the jail
  deriving Inhabited

/-! ### The path chain -/

/-- Each element is the parent of the next. -/
def Chained : List System.FilePath → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.parent = some a ∧ Chained (b :: rest)

/-- The parent directories of `p`, outermost (`/`) first, ending with `p` itself. -/
def pathChain (p : System.FilePath) : List System.FilePath :=
  let rec up (q : System.FilePath) (fuel : Nat) (acc : List System.FilePath) : List System.FilePath :=
    match fuel with
    | 0 => acc
    | f + 1 => match q.parent with
      | some par => if par == q then q :: acc else up par f (q :: acc)
      | none => q :: acc
  up p 64 []

private theorem up_chained (f : Nat) : ∀ (q : System.FilePath) (acc : List System.FilePath), Chained acc →
    (∀ a, acc.head? = some a → a.parent = some q) → Chained (pathChain.up q f acc) := by
  induction f with
  | zero => intro q acc h _; simpa [pathChain.up] using h
  | succ f ih =>
    intro q acc h hh
    have hq : Chained (q :: acc) := by
      cases acc with
      | nil => simp [Chained]
      | cons a rest => exact ⟨hh a rfl, h⟩
    unfold pathChain.up
    split
    · rename_i par hp
      split
      · exact hq
      · exact ih par (q :: acc) hq (by intro a ha; simp at ha; subst ha; exact hp)
    · exact hq

private theorem up_shape (f : Nat) : ∀ (q : System.FilePath) (acc : List System.FilePath), ∃ pre, pathChain.up q f acc = pre ++ acc ∧ pre.length ≤ f := by
  induction f with
  | zero => intro q acc; exact ⟨[], by simp [pathChain.up], by simp⟩
  | succ f ih =>
    intro q acc
    unfold pathChain.up
    split
    · rename_i par hp
      split
      · exact ⟨[q], rfl, by simp⟩
      · obtain ⟨pre, h1, h2⟩ := ih par (q :: acc)
        exact ⟨pre ++ [q], by simp [h1], by simp; omega⟩
    · exact ⟨[q], rfl, by simp⟩

/-- **Outermost first**: each directory of the chain is the parent of the next. -/
theorem pathChain_chained (p : System.FilePath) : Chained (pathChain p) :=
  up_chained 64 p [] trivial (by simp)

/-- The chain ends at the workspace itself. -/
theorem pathChain_last (p : System.FilePath) : (pathChain p).getLast? = some p := by
  unfold pathChain pathChain.up
  split
  · rename_i par hp
    split
    · simp
    · obtain ⟨pre, h1, _⟩ := up_shape 63 par [p]
      rw [h1]; simp
  · simp

theorem pathChain_length_le (p : System.FilePath) : (pathChain p).length ≤ 64 := by
  unfold pathChain pathChain.up
  split
  · rename_i par hp
    split
    · simp
    · obtain ⟨pre, h1, h2⟩ := up_shape 63 par [p]
      rw [h1]; simp; omega
  · simp

/-- The `AGENTS.md` files that may exist, outermost first (the handler keeps the ones that do). -/
def agentCandidates (workdir : System.FilePath) : List System.FilePath := (pathChain workdir).map (· / "AGENTS.md")

/-- Where skills may be found for a workspace: for each directory on the path, outermost first, `.agents/skills` then `.claude/skills`. -/
def skillRoots (workdir : System.FilePath) : List System.FilePath :=
  (pathChain workdir).flatMap fun d => [".agents/skills", ".claude/skills"].map fun sub => d / System.FilePath.mk sub

/-- The order a directory's skills are read in: by name (so one directory's duplicates resolve the same way every run). -/
def entryLt (a b : String) : Bool := a < b

/-- Where a skill appears inside the jail (`LungSpec.Jail.skillMount`: a child of `/tmp/skills` when the name is safe). -/
def mountOf (name : String) : String := LungSpec.Jail.skillMount name

/-- Why a skill was refused. -/
inductive SkillRefusal where
  | unsafeName (name : String)      -- the name is not one path component (empty, `/`, NUL, `.` or `..`)
  deriving DecidableEq, Repr

/-- The verdict on a skill: kept, or refused for its name. No rewriting: the name stays what the repository wrote. -/
def verdict (s : Skill) : Except SkillRefusal Skill :=
  if LungSpec.Jail.safeComponent s.name then .ok s else .error (.unsafeName s.name)

/-- The skills that may be mounted and listed, and the refusals of the others (in the order found). -/
def vet (xs : List Skill) : List Skill × List SkillRefusal :=
  (xs.filter fun s => LungSpec.Jail.safeComponent s.name,
   (xs.filter fun s => !LungSpec.Jail.safeComponent s.name).map fun s => .unsafeName s.name)

/-- **Every admitted skill has a safe name** (so its mount is a child of `/tmp/skills`). -/
theorem vet_safe {xs : List Skill} {s : Skill} (h : s ∈ (vet xs).1) : LungSpec.Jail.safeComponent s.name = true := by
  simp only [vet, List.mem_filter] at h; exact h.2

/-- **Nothing is dropped silently**: every skill found is admitted or named in a refusal, never both. -/
theorem vet_partition (xs : List Skill) (s : Skill) (h : s ∈ xs) :
    (s ∈ (vet xs).1 ∧ SkillRefusal.unsafeName s.name ∉ (vet xs).2) ∨ (s ∉ (vet xs).1 ∧ SkillRefusal.unsafeName s.name ∈ (vet xs).2) := by
  by_cases hs : LungSpec.Jail.safeComponent s.name = true
  · left
    refine ⟨by simp [vet, h, hs], ?_⟩
    simp only [vet, List.mem_map, List.mem_filter, not_exists, not_and]
    intro x hx1 hx
    have := SkillRefusal.unsafeName.inj hx
    simp [this, hs] at hx1
  · right
    have hs' : LungSpec.Jail.safeComponent s.name = false := by simpa using hs
    refine ⟨by simp [vet, hs'], ?_⟩
    simp only [vet, List.mem_map, List.mem_filter]
    exact ⟨s, ⟨h, by simp [hs']⟩, rfl⟩

/-- A refused skill is refused for exactly the predicate the jail applies: the verdict is `ok` iff the name is safe. -/
theorem verdict_ok_iff (s : Skill) : (∃ t, verdict s = .ok t) ↔ LungSpec.Jail.safeComponent s.name = true := by
  unfold verdict; split <;> simp_all

/-! ### Frontmatter -/

/-- The state of reading a frontmatter: the name and description so far, and the key whose indented continuation lines are being read. -/
structure FM where
  name : String := ""
  desc : String := ""
  cur : Option String := none

/-- A block scalar's marker (the value is on the following indented lines). -/
def isBlockMarker (v : String) : Bool := v == ">" || v == ">-" || v == "|" || v == "|-"

/-- A value with one pair of matching quotes removed. -/
def unquote (x : String) : String :=
  if x.length ≥ 2 && ((x.startsWith "\"" && x.endsWith "\"") || (x.startsWith "'" && x.endsWith "'")) then ((x.drop 1).dropEnd 1).toString else x

/-- One line of the frontmatter: `key: value` sets the key (a block marker leaves it empty for the lines below), an indented line continues `description`
(folded with a space) or `name` (joined as is); anything else is ignored. -/
def fmStep (st : FM) (l : String) : FM :=
  let isIndented := l.startsWith " " || l.startsWith "\t"
  if !isIndented && l.contains ':' then
    let k := (l.splitOn ":").head!.trimAscii.toString
    let v := (":".intercalate ((l.splitOn ":").drop 1)).trimAscii.toString
    let v := if isBlockMarker v then "" else unquote v
    let st := { st with cur := some k }
    if k == "name" then { st with name := v }
    else if k == "description" then { st with desc := v }
    else st
  else if isIndented && st.cur == some "description" then
    { st with desc := (if st.desc.isEmpty then "" else st.desc ++ " ") ++ l.trimAscii.toString }
  else if isIndented && st.cur == some "name" then
    { st with name := st.name ++ l.trimAscii.toString }
  else st

/-- The lines between the opening fence (the first line, which must be `---`) and the next `---` line; `none` without the opening fence. -/
def frontmatterBody (text : String) : Option (List String) :=
  let ls := text.splitOn "\n"
  if (ls.head?.map (·.trimAscii.toString)) == some "---" then some ((ls.drop 1).takeWhile fun l => l.trimAscii.toString != "---") else none

/-- `name` and `description` from a `SKILL.md`'s frontmatter, tolerating folded (`>-`) and literal (`|`) block scalars. -/
def parseFrontmatter (text : String) : Option (String × String) :=
  match frontmatterBody text with
  | none => none
  | some body =>
    let st := body.foldl fmStep {}
    if st.name.isEmpty || st.desc.isEmpty then none else some (st.name, st.desc)

/-- **A skill has a name and a description.** -/
theorem parseFrontmatter_ne_empty {text n d : String} (h : parseFrontmatter text = some (n, d)) : n ≠ "" ∧ d ≠ "" := by
  unfold parseFrontmatter at h
  split at h
  · simp at h
  · rename_i body hb
    simp only at h
    split at h
    · simp at h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
      constructor
      · intro e; simp [e] at hne
      · intro e; simp [e] at hne

theorem frontmatterBody_fenced {text : String} {body : List String} (h : frontmatterBody text = some body) :
    (text.splitOn "\n").head?.map (·.trimAscii.toString) = some "---" := by
  unfold frontmatterBody at h
  by_cases hc : ((text.splitOn "\n").head?.map (·.trimAscii.toString) == some "---") = true
  · simpa using hc
  · simp only [hc] at h; simp at h

/-- Only a text that opens with the `---` fence is a skill. -/
theorem parseFrontmatter_fenced {text n d : String} (h : parseFrontmatter text = some (n, d)) :
    (text.splitOn "\n").head?.map (·.trimAscii.toString) = some "---" := by
  unfold parseFrontmatter at h
  cases hb : frontmatterBody text with
  | none => simp [hb] at h
  | some body => exact frontmatterBody_fenced hb

/-! ### Which skill keeps a name -/

/-- Add a skill found closer to the workspace: it replaces any skill already found under its name. -/
def addSkill (found : List Skill) (s : Skill) : List Skill := found.filter (·.name != s.name) ++ [s]

/-- The skills of a path, given in the order found (outermost directory first). -/
def stack (xs : List Skill) : List Skill := xs.foldl addSkill []

/-- **Closest wins**: the skill added last is the one that answers to its name. -/
theorem addSkill_closest_wins (found : List Skill) (s : Skill) : (addSkill found s).find? (·.name == s.name) = some s := by
  unfold addSkill
  rw [List.find?_append, List.find?_filter]
  have : found.find? (fun a => decide ((a.name != s.name) = true ∧ (a.name == s.name) = true)) = none := by
    rw [List.find?_eq_none]; intro a _; simp
  rw [this]; simp

/-- Skills with other names are kept. -/
theorem addSkill_keeps {found : List Skill} {s t : Skill} (ht : t ∈ found) (hn : t.name ≠ s.name) : t ∈ addSkill found s := by
  unfold addSkill; simp [ht, hn]

theorem addSkill_names_nodup {found : List Skill} (s : Skill) (h : (found.map (·.name)).Nodup) : ((addSkill found s).map (·.name)).Nodup := by
  unfold addSkill
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · exact (h.sublist ((List.filter_sublist).map _))
  · intro a ha b hb
    simp at hb; subst hb
    simp [List.mem_map, List.mem_filter] at ha
    obtain ⟨t, ⟨_, ht⟩, rfl⟩ := ha
    simpa using ht

/-- The skills the agent is told about have distinct names. -/
theorem stack_nodup (xs : List Skill) : ((stack xs).map (·.name)).Nodup := by
  unfold stack
  suffices ∀ (init : List Skill), (init.map (·.name)).Nodup → ((xs.foldl addSkill init).map (·.name)).Nodup from this [] (by simp)
  induction xs with
  | nil => intro init h; simpa using h
  | cons x xs ih => intro init h; exact ih (addSkill init x) (addSkill_names_nodup x h)

private theorem foldl_addSkill_mem (xs init : List Skill) (s : Skill) (h : s ∈ xs.foldl addSkill init) : s ∈ init ∨ s ∈ xs := by
  induction xs generalizing init with
  | nil => simpa using h
  | cons x xs ih =>
    rcases ih _ h with h | h
    · simp only [addSkill, List.mem_append, List.mem_filter, List.mem_singleton] at h
      rcases h with h | h
      · exact .inl h.1
      · exact .inr (by simp [h])
    · exact .inr (by simp [h])

/-- Every skill the agent is told about was found. -/
theorem stack_mem {xs : List Skill} {s : Skill} (h : s ∈ stack xs) : s ∈ xs := by
  rcases foldl_addSkill_mem xs [] s h with h | h <;> simp_all

/-- The skills the agent is told about and the jail mounts, from the ones found (outermost directory first): the refused are set aside, then the closest wins. -/
def skillsOf (found : List Skill) : List Skill × List SkillRefusal := ((stack (vet found).1), (vet found).2)

/-- **Every skill the agent is told about, and mounts, has a safe name**: the pipeline is `skillsOf`. -/
theorem stack_vet_safe (xs : List Skill) : ∀ s ∈ (skillsOf xs).1, LungSpec.Jail.safeComponent s.name = true :=
  fun _ h => vet_safe (stack_mem h)

/-- The last skill found under a name is the one kept. -/
theorem stack_last_wins (xs : List Skill) (s : Skill) : (stack (xs ++ [s])).find? (·.name == s.name) = some s := by
  unfold stack
  rw [List.foldl_append]
  exact addSkill_closest_wins _ s

/-- No name that was found is lost: every skill found is answered by one of the same name. -/
theorem stack_names (xs : List Skill) (s : Skill) (hs : s ∈ xs) : ∃ t ∈ stack xs, t.name = s.name := by
  unfold stack
  suffices ∀ (init : List Skill), (s ∈ xs ∨ ∃ t ∈ init, t.name = s.name) → ∃ t ∈ xs.foldl addSkill init, t.name = s.name from this [] (Or.inl hs)
  clear hs
  induction xs with
  | nil =>
    intro init h
    rcases h with h | h
    · simp at h
    · simpa using h
  | cons x xs ih =>
    intro init h
    apply ih (addSkill init x)
    by_cases hx : s.name = x.name
    · right; exact ⟨x, by simp [addSkill], hx.symm⟩
    · rcases h with h | ⟨t, ht, htn⟩
      · left
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [h]) hx
        · exact h
      · right; exact ⟨t, addSkill_keeps ht (by rw [htn]; exact hx), htn⟩

/-! ### The text -/

/-- The heading of the stacked `AGENTS.md` files. -/
def agentsHeader : String :=
  "\n\n---\nINSTRUCTIONS FROM THE OWNERS OF THIS WORKSPACE (AGENTS.md files, outermost first; the later, more specific ones win where they differ). They bind you: where they conflict with the task, follow them and say so.\n"

/-- One `AGENTS.md`: its path and its text. -/
def agentBlock (path content : String) : String := s!"\n### {path}\n\n" ++ content ++ "\n"

/-- The heading of the skill list; its example names the first skill's mount. -/
def skillsHeader (firstMount : String) : String :=
  "\n\n---\nSKILLS. Specialised instructions you can load when the task matches one: read its SKILL.md first (for example `print(read('" ++ firstMount ++ "/SKILL.md'))`), then follow it; paths inside a skill are relative to its own directory. Only the name and description are shown here.\n\n"

def skillLine (s : Skill) : String := s!"- {s.name}: {s.description}\n  location: {s.mount}/SKILL.md\n"

/-- The lines of the skill list, one per skill, in order. -/
def skillLines (skills : List Skill) : List String := skills.map skillLine

/-- The text appended to the system prompt: the stacked `AGENTS.md` files (path, text), then the skill listing. -/
def render (agents : List (String × String)) (skills : List Skill) : String :=
  (if agents.isEmpty then "" else agentsHeader ++ String.join (agents.map fun (p, c) => agentBlock p c)) ++
  (match skills with
   | [] => ""
   | s :: _ => skillsHeader s.mount ++ String.join (skillLines skills))

/-- The refusals, named in the text (the system text is journaled): each name is quoted and escaped so it cannot continue the line. Nothing, when nothing was refused. -/
def refusedBlock : List SkillRefusal → String
  | [] => ""
  | rs => "\n" ++ "\n---\nSKILLS REFUSED (the name is not one safe path component: not empty, no `/`, no NUL, not `.` or `..`). Not mounted and not listed: " ++
    ", ".intercalate (rs.map fun | .unsafeName n => n.quote) ++ ".\n"

/-- The text appended to the system prompt, refusals included. -/
def renderWith (agents : List (String × String)) (skills : List Skill) (refused : List SkillRefusal) : String :=
  render agents skills ++ refusedBlock refused

/-- The text from the skills as FOUND (before any is refused or shadowed): `skillsOf` decides which are listed and which refused. -/
def textOf (agents : List (String × String)) (found : List Skill) : String := renderWith agents (skillsOf found).1 (skillsOf found).2

/-- With nothing to say it says nothing. -/
theorem render_empty : render [] [] = "" := by simp [render]

/-- A refusal is never silent: any refusal makes the text name it; with none the text is the one without. -/
theorem renderWith_nil (agents : List (String × String)) (skills : List Skill) : renderWith agents skills [] = render agents skills := by
  unfold renderWith
  rw [show refusedBlock [] = "" from rfl, String.append_empty]

theorem refusedBlock_ne_empty {r : SkillRefusal} {rs : List SkillRefusal} : refusedBlock (r :: rs) ≠ "" := by
  intro h
  have := congrArg String.length h
  simp only [refusedBlock, String.length_append] at this
  have h1 : ("\n" : String).length = 1 := by decide
  have h0 : ("" : String).length = 0 := rfl
  omega

/-- The files that go into the text: those along the path, then the extra ones the environment names that exist and are not already there. -/
def withExtras (agents : List String) (extras : List (String × Bool)) : List String :=
  agents ++ (extras.foldl (fun acc (f, ex) => if !f.isEmpty && ex && !(agents ++ acc).contains f then acc ++ [f] else acc) [])

theorem withExtras_prefix (agents : List String) (extras : List (String × Bool)) : agents <+: withExtras agents extras := ⟨_, rfl⟩

private theorem extras_nodup (agents : List String) (extras : List (String × Bool)) :
    ∀ acc : List String, (agents ++ acc).Nodup →
      (agents ++ extras.foldl (fun acc (f, ex) => if !f.isEmpty && ex && !(agents ++ acc).contains f then acc ++ [f] else acc) acc).Nodup := by
  induction extras with
  | nil => intro acc h; simpa using h
  | cons e rest ih =>
    intro acc h
    obtain ⟨f, ex⟩ := e
    simp only [List.foldl_cons]
    apply ih
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hn : f ∉ agents ++ acc := by simpa using hc.2
      rw [← List.append_assoc, List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      intro e; subst e; exact hn ha
    · exact h

/-- **No file is stacked twice**, whatever the environment lists. -/
theorem withExtras_nodup (agents : List String) (extras : List (String × Bool)) (h : agents.Nodup) : (withExtras agents extras).Nodup :=
  extras_nodup agents extras [] (by simpa using h)

/-! ### Non-vacuity witnesses -/

private def sampleAlpha : Skill :=
  { name := "alpha", description := "first", dir := ⟨"/a"⟩, mount := "/tmp/skills/alpha" }

private def sampleAlphaInner : Skill :=
  { name := "alpha", description := "second", dir := ⟨"/b"⟩, mount := "/tmp/skills/alpha" }

private def sampleBeta : Skill :=
  { name := "beta", description := "beta desc", dir := ⟨"/c"⟩, mount := "/tmp/skills/beta" }

private def sampleBad : Skill :=
  { name := "../evil", description := "bad", dir := ⟨"/bad"⟩, mount := "/tmp/skills/../evil" }

/-- Non-vacuity for `vet_safe`, `vet_partition`, and `verdict_ok_iff` (admitted branch): `sampleAlpha` is admitted, not refused, and passes `verdict`. -/
example : sampleAlpha ∈ [sampleAlpha, sampleBad] ∧
    sampleAlpha ∈ (vet [sampleAlpha, sampleBad]).1 ∧
    SkillRefusal.unsafeName sampleAlpha.name ∉ (vet [sampleAlpha, sampleBad]).2 ∧
    LungSpec.Jail.safeComponent sampleAlpha.name = true ∧
    (∃ t, verdict sampleAlpha = .ok t) := by
  refine ⟨by simp, ?_, ?_, ?_, ⟨sampleAlpha, ?_⟩⟩
  · simp [vet, sampleAlpha, sampleBad, LungSpec.Jail.safeComponent, String.contains]
  · simp [vet, sampleAlpha, sampleBad, LungSpec.Jail.safeComponent, String.contains]
  · simp [sampleAlpha, LungSpec.Jail.safeComponent, String.contains]
  · simp [verdict, sampleAlpha, LungSpec.Jail.safeComponent, String.contains]

/-- Non-vacuity for `vet_partition` and `verdict_ok_iff` (refused branch): `sampleBad` is in the input, omitted from `(vet _).1`, and named in `(vet _).2`. -/
example : sampleBad ∈ [sampleAlpha, sampleBad] ∧
    sampleBad ∉ (vet [sampleAlpha, sampleBad]).1 ∧
    SkillRefusal.unsafeName sampleBad.name ∈ (vet [sampleAlpha, sampleBad]).2 ∧
    LungSpec.Jail.safeComponent sampleBad.name = false := by
  simp [vet, sampleAlpha, sampleBad, LungSpec.Jail.safeComponent, String.contains]

/- Non-vacuity for `parseFrontmatter_ne_empty`, `frontmatterBody_fenced`, and `parseFrontmatter_fenced`
   (`String.splitOn` and `String.trimAscii` do not reduce in the kernel, so `#guard` runs the compiled path):
   a fenced `SKILL.md` produces a body and non-empty `name` and `description`. -/
#guard (frontmatterBody "---
name: alpha
description: first
---
").isSome == true
#guard parseFrontmatter "---
name: alpha
description: first
---
" == some ("alpha", "first")
#guard (("---
name: alpha
description: first
---
".splitOn "
").head?.map (·.trimAscii.toString)) == some "---"

/-- Non-vacuity for `addSkill_keeps`, `addSkill_names_nodup`, `stack_mem`, and `stack_names`:
    distinct-named skills keep `Nodup`, `sampleAlpha` stays in `stack [sampleAlpha, sampleBeta]`, and `sampleAlphaInner` replaces `sampleAlpha`. -/
example : ([sampleAlpha].map (·.name)).Nodup ∧
    sampleAlpha ∈ [sampleAlpha] ∧
    sampleAlpha.name ≠ sampleBeta.name ∧
    sampleAlpha ∈ addSkill [sampleAlpha] sampleBeta ∧
    sampleBeta ∈ stack [sampleAlpha, sampleBeta] ∧
    (stack [sampleAlpha, sampleAlphaInner]).find? (·.name == "alpha") = some sampleAlphaInner := by
  refine ⟨by decide, by simp, by decide, ?_, ?_, ?_⟩
  · simp [addSkill, sampleAlpha, sampleBeta]
  · simp [stack, addSkill, sampleAlpha, sampleBeta]
  · simp [stack, addSkill, sampleAlpha, sampleAlphaInner]

/-- Non-vacuity for `withExtras_nodup`: `["/a/AGENTS.md"]` is `Nodup` and `withExtras` appends only unseen existing files. -/
example : (["/a/AGENTS.md"] : List String).Nodup ∧
    withExtras ["/a/AGENTS.md"] [("/b/AGENTS.md", true), ("/a/AGENTS.md", true)] =
      ["/a/AGENTS.md", "/b/AGENTS.md"] := by
  refine ⟨by decide, by simp [withExtras]⟩

end LungSpec.Instructions
