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

/-! ### Monadic orchestration (`Lung.Instructions`) -/

/-- Every `AGENTS.md` on the path from the root down to `workdir` that exists, outermost first. -/
def agentsFilesM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (workdir : System.FilePath) : m (Array System.FilePath) := do
  let kept ← (agentCandidates workdir).filterM pathExists
  pure kept.toArray

/-- Probe one entry of a skill directory: read `SKILL.md` if present and resolve its real path when readable. -/
def probeEntryM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (root : System.FilePath) (fileName : String) : m Probe := do
  let entryPath := root / fileName
  let md := entryPath / "SKILL.md"
  let text ← if ← pathExists md then some <$> readFile md else pure none
  let real ← if text.isSome then realPathOrSelf entryPath else pure entryPath
  pure (fileName, text, real)

/-- Discover skills along `scanRoots`: disabled when `LUNG_SKILLS=0`, otherwise probing each existing directory. -/
def foundSkillsM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (isDir : System.FilePath → m Bool)
    (readDirNames : System.FilePath → m (List String))
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (workdir : System.FilePath) : m (Array Skill) := do
  let skillsEnv ← getEnv "LUNG_SKILLS"
  let dirs ← (scanRoots skillsEnv workdir).mapM fun root => do
    if ← isDir root then
      let names ← readDirNames root
      names.mapM (probeEntryM pathExists readFile realPathOrSelf root)
    else
      pure []
  pure (found dirs).toArray

/-- Load each `AGENTS.md` file and render the combined system prompt instructions with `textOf`. -/
def renderM {m : Type → Type} [Monad m]
    (readFile : System.FilePath → m String)
    (agents : Array System.FilePath) (found : Array Skill) : m String := do
  let loaded ← agents.toList.mapM fun f => do pure (f.toString, ← readFile f)
  pure (textOf loaded found.toList)

/-- Orchestrate orientation loading according to `plan` (`LUNG_ORIENT`, `LUNG_ORIENT_FILES`, `workdir`, `withSkills`). -/
def orientationM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (pathExists : System.FilePath → m Bool)
    (readAgents : System.FilePath → m (Array System.FilePath))
    (readSkills : System.FilePath → m (Array Skill))
    (renderText : Array System.FilePath → Array Skill → m String)
    (workdir : Option String) (withSkills : Bool) : m String := do
  let orientEnv ← getEnv "LUNG_ORIENT"
  let filesEnv ← getEnv "LUNG_ORIENT_FILES"
  match plan orientEnv filesEnv workdir withSkills with
  | none => pure ""
  | some o =>
    let along ← match o.workdir with
      | some w => readAgents w
      | none => pure #[]
    let extras ← o.extraFiles.mapM fun (f : String) => do pure (f, ← pathExists f)
    let agents := (withExtras (along.toList.map (·.toString)) extras).map System.FilePath.mk
    let skills ← match o.skillsFor with
      | some w => readSkills w
      | none => pure #[]
    renderText agents.toArray skills

/-! ### Theorems for monadic orchestration -/

private theorem filterAuxM_const_false {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ (xs acc : List α), List.filterAuxM (fun _ => (pure false : m Bool)) xs acc = pure acc
  | [], _ => rfl
  | _ :: xs, acc => by simp [List.filterAuxM, filterAuxM_const_false xs acc]

private theorem filterAuxM_const_true {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ (xs acc : List α), List.filterAuxM (fun _ => (pure true : m Bool)) xs acc = pure (xs.reverse ++ acc)
  | [], acc => by simp [List.filterAuxM]
  | x :: xs, acc => by simp [List.filterAuxM, filterAuxM_const_true xs (x :: acc)]

private theorem mapM_loop_const_nil {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} :
    ∀ (xs : List α) (bacc : List (List β)),
      List.mapM.loop (fun _ => (pure ([] : List β) : m (List β))) xs bacc =
        pure (bacc.reverse ++ xs.map fun _ => [])
  | [], bacc => by simp [List.mapM.loop]
  | _ :: xs, bacc => by
    simp [List.mapM.loop, mapM_loop_const_nil xs ([] :: bacc)]

private theorem flatMap_replicate_nil {α : Type} :
    ∀ xs : List α, (xs.map fun _ => ([] : List Probe)).flatMap skillsIn = []
  | [] => rfl
  | _ :: xs => by simpa [skillsIn, sortProbes] using flatMap_replicate_nil xs

/-- When no candidate `AGENTS.md` exists, `agentsFilesM` returns `#[]`. -/
theorem agentsFilesM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (workdir : System.FilePath) :
    agentsFilesM (m := m) (fun _ => pure false) workdir = pure #[] := by
  simp [agentsFilesM, List.filterM, filterAuxM_const_false]

/-- When every candidate `AGENTS.md` exists, `agentsFilesM` returns all `agentCandidates workdir`. -/
theorem agentsFilesM_all {m : Type → Type} [Monad m] [LawfulMonad m]
    (workdir : System.FilePath) :
    agentsFilesM (m := m) (fun _ => pure true) workdir = pure (agentCandidates workdir).toArray := by
  simp [agentsFilesM, List.filterM, filterAuxM_const_true]

/-- When `SKILL.md` does not exist, `probeEntryM` returns `(fileName, none, root / fileName)` without reading or resolving symlinks. -/
theorem probeEntryM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (root : System.FilePath) (fileName : String) :
    probeEntryM (fun _ => pure false) readFile realPathOrSelf root fileName = pure (fileName, none, root / fileName) := by
  simp [probeEntryM]

/-- When `SKILL.md` exists, `probeEntryM` reads it and resolves `realPathOrSelf (root / fileName)`. -/
theorem probeEntryM_present {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (root : System.FilePath) (fileName : String) :
    probeEntryM (fun _ => pure true) readFile realPathOrSelf root fileName = (do
      let entryPath := root / fileName
      let t ← readFile (entryPath / "SKILL.md")
      let real ← realPathOrSelf entryPath
      pure (fileName, some t, real)) := by
  simp [probeEntryM]

/-- When `LUNG_SKILLS=0`, `foundSkillsM` scans no directories and returns `#[]`. -/
theorem foundSkillsM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (isDir : System.FilePath → m Bool)
    (readDirNames : System.FilePath → m (List String))
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (workdir : System.FilePath) :
    foundSkillsM (fun _ => pure (some "0")) isDir readDirNames pathExists readFile realPathOrSelf workdir = pure #[] := by
  simp [foundSkillsM, scanRoots, off, found]

/-- When no scan root is a directory, `foundSkillsM` returns `#[]`. -/
theorem foundSkillsM_non_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readDirNames : System.FilePath → m (List String))
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (realPathOrSelf : System.FilePath → m System.FilePath)
    (workdir : System.FilePath) :
    foundSkillsM getEnv (fun _ => pure false) readDirNames pathExists readFile realPathOrSelf workdir =
      (do let _ ← getEnv "LUNG_SKILLS"; pure #[]) := by
  simp only [foundSkillsM]
  refine bind_congr fun skillsEnv => ?_
  have hm : List.mapM (fun root => do
      let b ← (pure false : m Bool)
      if b then do
        let names ← readDirNames root
        names.mapM (probeEntryM pathExists readFile realPathOrSelf root)
      else pure ([] : List Probe)) (scanRoots skillsEnv workdir) =
      pure ((scanRoots skillsEnv workdir).map fun _ => ([] : List Probe)) := by
    have hfun : (fun root => do
        let b ← (pure false : m Bool)
        if b then do
          let names ← readDirNames root
          names.mapM (probeEntryM pathExists readFile realPathOrSelf root)
        else pure ([] : List Probe)) = (fun _ => pure ([] : List Probe)) := by
      funext root; simp
    rw [hfun, List.mapM, mapM_loop_const_nil (m := m) (β := Probe) (scanRoots skillsEnv workdir) []]
    simp
  rw [hm]
  simp [found, flatMap_replicate_nil]

/-- With no `AGENTS.md` files and no skills, `renderM` returns `""` without reading any file. -/
theorem renderM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : System.FilePath → m String) :
    renderM readFile #[] #[] = pure "" := by
  simp [renderM, textOf, skillsOf, vet, stack, renderWith, render, refusedBlock]

/-- When `LUNG_ORIENT=0`, `orientationM` returns `""` without reading `AGENTS.md` files, extra files, or skills. -/
theorem orientationM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (readAgents : System.FilePath → m (Array System.FilePath))
    (readSkills : System.FilePath → m (Array Skill))
    (renderText : Array System.FilePath → Array Skill → m String)
    (workdir : Option String) (withSkills : Bool) :
    orientationM (fun k => pure (if k == "LUNG_ORIENT" then some "0" else none))
      pathExists readAgents readSkills renderText workdir withSkills = pure "" := by
  simp [orientationM, plan, off]

/-- When `withSkills = false` and `LUNG_ORIENT` is enabled, `orientationM` does not call `readSkills`. -/
theorem orientationM_no_skills {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (readAgents : System.FilePath → m (Array System.FilePath))
    (readSkills : System.FilePath → m (Array Skill))
    (renderText : Array System.FilePath → Array Skill → m String)
    (filesEnv : Option String) (w : String)
    (hextras : (filesEnv.getD "").splitOn ":" = [w]) :
    orientationM (fun k => pure (if k == "LUNG_ORIENT_FILES" then filesEnv else none))
      pathExists readAgents readSkills renderText (some w) false = (do
        let along ← readAgents w
        let ex ← pathExists w
        let agents := (withExtras (along.toList.map (·.toString)) [(w, ex)]).map System.FilePath.mk
        renderText agents.toArray #[]) := by
  have hplan : plan none filesEnv (some w) false = some { workdir := some w, skillsFor := none, extraFiles := [w] } := by
    simp [plan, off, hextras]
  simp [orientationM, hplan, List.mapM, List.mapM.loop]

/-- Non-vacuity witnesses on `Id`. -/
example : (agentsFilesM (m := Id) (fun _ => false) "/tmp/work").run = #[] := by
  exact congrArg Id.run (agentsFilesM_empty (m := Id) "/tmp/work")

example : (probeEntryM (m := Id) (fun _ => false) (fun _ => "") (fun p => p) "/skills" "alpha").run =
    ("alpha", none, System.FilePath.mk "/skills" / "alpha") := by
  exact congrArg Id.run (probeEntryM_missing (m := Id) (fun _ => "") (fun p => p) "/skills" "alpha")

example : (foundSkillsM (m := Id) (fun _ => some "0") (fun _ => true) (fun _ => ["a"]) (fun _ => true) (fun _ => "") (fun p => p) "/tmp/work").run = #[] := by
  exact congrArg Id.run (foundSkillsM_off (m := Id) (fun _ => true) (fun _ => ["a"]) (fun _ => true) (fun _ => "") (fun p => p) "/tmp/work")

example : (renderM (m := Id) (fun _ => "") #[] #[]).run = "" := rfl

example : (orientationM (m := Id) (fun k => if k == "LUNG_ORIENT" then some "0" else none)
    (fun _ => false) (fun _ => #[]) (fun _ => #[]) (fun _ _ => "nonempty") (some "/tmp/work") true).run = "" := rfl
end LungSpec.InstructionsPlan
