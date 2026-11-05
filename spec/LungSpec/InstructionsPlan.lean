import LungSpec.Instructions
/-! # Finding the instructions: what is read, what is a skill, what the system text is built of, as functions (glue F1b: `Lung.Instructions`'s deciding code)

`LungSpec.Instructions` decides the path chain, the frontmatter, which skill keeps a name and the text. What stayed in the handler (`foundSkills`, `orientation`) was the
choosing around the reads: whether discovery is switched off, which directories are scanned and in what order, which entry of a directory is a skill (it has a `SKILL.md`
whose frontmatter parses), the name it is mounted under, whether the system text is built at all and from which workspace, and which extra files the environment adds. Here each
is a function. The handler lists a directory, reads a file, resolves a path; it hands what it read to `found` and the variables to `scanRoots` and `plan`, and performs the plan.

* **A switch is off exactly at `0`**, and then nothing is read (`scanRoots_off`, `plan_off`): no skill directory is listed, no file is stacked.
* **The directories scanned are the path's** (`scanRoots_on`: `skillRoots`, outermost first) and the skills found are those of each directory in that order
  (`found_cons`, `found_nil`), so the closest directory comes last and `stack` lets it win.
* **A skill is an entry that has a `SKILL.md` with a frontmatter** (`skillOf_none_text`, `skillOf_none_frontmatter`); it is named by the frontmatter, mounted where the jail
  mounts that name (`skillOf_mount`), has a non-empty name (`skillOf_name_ne_empty`) and lives where the handler resolved it (`skillOf_dir`). A directory's skills are read by file name
  (`skillsIn_sorted`) and none is invented or dropped (`mem_skillsIn`).
* **What the system text is built from** (`plan_workdir`, `plan_skills_iff`): the workspace's chain and, only when the role asks for skills and has a workspace, its skills; the extra
  files are the environment's colon-separated list.

What is **not** proved: that the handler lists every directory of `scanRoots`, reads every `SKILL.md` it finds and passes the real path it resolved; that a file read is the file's
text. `impl/Lung/InstructionsPlanCheck.lean` pins every function against the code `Instructions.lean` held. -/
namespace LungSpec.InstructionsPlan
open LungSpec.Instructions

/-! ### What a scan reads -/

/-- An entry of a skill directory, as the handler read it: its file name, its `SKILL.md` text (none when it has none) and its real directory. -/
abbrev Probe := String × Option String × System.FilePath

/-- The directories skills are looked for in: none when `LUNG_SKILLS=0`; else the path's, outermost first. -/
def scanRoots (skillsEnv : Option String) (workdir : System.FilePath) : List System.FilePath :=
  if off skillsEnv then [] else skillRoots workdir

theorem scanRoots_off (v : Option String) (w : System.FilePath) (h : off v = true) : scanRoots v w = [] := by simp [scanRoots, h]

theorem scanRoots_on (v : Option String) (w : System.FilePath) (h : off v = false) : scanRoots v w = skillRoots w := by simp [scanRoots, h]

/-- The skill an entry is, if it is one: it has a `SKILL.md` whose frontmatter names it and describes it. -/
def skillOf (p : Probe) : Option Skill := do
  let text ← p.2.1
  let (n, desc) ← parseFrontmatter text
  pure { name := n, description := desc, dir := p.2.2, mount := mountOf n }

/-- The entries of a directory in the order they are read: by file name. -/
def sortProbes (ps : List Probe) : List Probe := ps.mergeSort fun a b => !entryLt b.1 a.1

/-- The skills of one directory, read in file-name order. -/
def skillsIn (ps : List Probe) : List Skill := (sortProbes ps).filterMap skillOf

/-- The skills found, as written: those of each scanned directory, in the order scanned. -/
def found (dirs : List (List Probe)) : List Skill := dirs.flatMap skillsIn

theorem found_nil : found [] = [] := rfl

theorem found_cons (d : List Probe) (ds : List (List Probe)) : found (d :: ds) = skillsIn d ++ found ds := by simp [found]

theorem skillOf_none_text (n : String) (d : System.FilePath) : skillOf (n, none, d) = none := rfl

theorem skillOf_none_frontmatter (n text : String) (d : System.FilePath) (h : parseFrontmatter text = none) : skillOf (n, some text, d) = none := by
  simp [skillOf, h]

theorem skillOf_mount {p : Probe} {s : Skill} (h : skillOf p = some s) : s.mount = mountOf s.name := by
  obtain ⟨n, text, d⟩ := p
  simp only [skillOf] at h
  cases text with
  | none => simp at h
  | some t =>
    cases hp : parseFrontmatter t with
    | none => simp [hp] at h
    | some nd => obtain ⟨n', desc⟩ := nd; simp [hp] at h; subst h; rfl

theorem skillOf_name_ne_empty {p : Probe} {s : Skill} (h : skillOf p = some s) : s.name ≠ "" := by
  obtain ⟨n, text, d⟩ := p
  simp only [skillOf] at h
  cases text with
  | none => simp at h
  | some t =>
    cases hp : parseFrontmatter t with
    | none => simp [hp] at h
    | some nd =>
      obtain ⟨n', desc⟩ := nd
      simp [hp] at h; subst h
      exact (parseFrontmatter_ne_empty hp).1

theorem skillOf_dir {p : Probe} {s : Skill} (h : skillOf p = some s) : s.dir = p.2.2 := by
  obtain ⟨n, text, d⟩ := p
  simp only [skillOf] at h
  cases text with
  | none => simp at h
  | some t =>
    cases hp : parseFrontmatter t with
    | none => simp [hp] at h
    | some nd => obtain ⟨n', desc⟩ := nd; simp [hp] at h; subst h; rfl

/-- **None is invented or dropped**: a directory's skills are those of its entries. -/
theorem mem_skillsIn (ps : List Probe) (s : Skill) : s ∈ skillsIn ps ↔ ∃ p ∈ ps, skillOf p = some s := by
  simp [skillsIn, sortProbes, List.mem_filterMap, (List.mergeSort_perm ps _).mem_iff]

/-- A directory's entries are read in file-name order. -/
theorem skillsIn_sorted (ps : List Probe) : (sortProbes ps).Pairwise fun a b => a.1 ≤ b.1 := by
  have key : ∀ a b : String, (!entryLt b a) = true ↔ a ≤ b := by
    intro a b; simp [entryLt, String.not_lt]
  have := List.pairwise_mergeSort (le := fun (a b : Probe) => !entryLt b.1 a.1)
    (by intro a b c hab hbc; exact (key _ _).2 (String.le_trans ((key _ _).1 hab) ((key _ _).1 hbc)))
    (by intro a b; simp only [Bool.or_eq_true]; exact (String.le_total a.1 b.1).elim (fun h => Or.inl ((key _ _).2 h)) fun h => Or.inr ((key _ _).2 h)) ps
  exact this.imp fun h => (key _ _).1 h

/-! ### What the system text is built from -/

/-- What the handler builds the instructions text from: the workspace whose `AGENTS.md` chain is stacked, the workspace whose skills are listed (none: no skills), and the
colon-separated list of extra files. -/
structure Orient where
  workdir    : Option String
  skillsFor  : Option String
  extraFiles : List String

/-- Whether and from what the text is built: `LUNG_ORIENT=0` builds none (`none`); else the workspace (if the role has one), its skills when the role asks for them, and the
extra files `LUNG_ORIENT_FILES` lists. -/
def plan (orientEnv filesEnv : Option String) (workdir : Option String) (withSkills : Bool) : Option Orient :=
  if off orientEnv then none
  else some { workdir, skillsFor := if withSkills then workdir else none, extraFiles := (filesEnv.getD "").splitOn ":" }

theorem plan_off (f : Option String) (w : Option String) (s : Bool) : plan (some "0") f w s = none := by simp [plan, off]

theorem plan_workdir (o f : Option String) (w : Option String) (s : Bool) (h : off o = false) :
    ∃ p, plan o f w s = some p ∧ p.workdir = w := by
  refine ⟨{ workdir := w, skillsFor := if s then w else none, extraFiles := (f.getD "").splitOn ":" }, ?_, rfl⟩
  simp [plan, h]

/-- Skills are listed only when the role asks for them and has a workspace. -/
theorem plan_skills_iff (o f : Option String) (w : Option String) (s : Bool) (p : Orient) (h : plan o f w s = some p) :
    p.skillsFor = if s then w else none := by
  unfold plan at h
  split at h
  · simp at h
  · simp at h; subst h; rfl

end LungSpec.InstructionsPlan
