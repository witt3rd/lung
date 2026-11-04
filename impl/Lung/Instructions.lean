import LungSpec.Instructions
/-! The instructions a workspace gives its agent: stacked `AGENTS.md` files and skills.

**AGENTS.md** files stack along the path tree: every `AGENTS.md` from the filesystem root down to the workspace, outermost
first (so `~/AGENTS.md` sets the machine's rules, a repo's file its own, and the more specific text comes last and wins).
Ones *below* the workspace are nested and apply only to their subtree: the python guest tells the agent about one the first
time it touches a file under it (`guest.py`, `LUNG_AGENTS_SEEN` lists what was loaded up front).

**Skills** follow the Agent Skills convention (agentskills.io): a directory with a `SKILL.md` whose frontmatter has a `name`
and a `description`. They are found in `<dir>/.agents/skills/` and `<dir>/.claude/skills/` for the workspace and every
ancestor (so `~/.agents/skills` is the user's), the *closest* one wins a name collision. Progressive disclosure: only
the name, description and location go into the system text; the agent reads a skill's `SKILL.md` when the task matches. The jail
hides `$HOME`, and skill directories are often symlinks into a repo under it, so each skill's real directory is mounted
read-only at `/tmp/skills/<name>` and that is the location the agent is given. -/

namespace Lung.Instructions
open LungSpec.Instructions

/-- Every `AGENTS.md` on the path from the root down to `workdir`, outermost first (`LungSpec.Instructions.agentCandidates`, the ones that exist). -/
def agentsFiles (workdir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for f in agentCandidates workdir do
    if ← f.pathExists then out := out.push f
  pure out

/-- Skills visible from `workdir`: the directories of `LungSpec.Instructions.skillRoots` in order, the skills of each read by name; the spec decides what a
`SKILL.md` says (`parseFrontmatter`) and which skill keeps a name (`stack`: the closest wins). `LUNG_SKILLS=0` turns discovery off. -/
def discoverSkills (workdir : System.FilePath) : IO (Array Skill) := do
  if off (← IO.getEnv "LUNG_SKILLS") then return #[]
  let mut found : Array Skill := #[]
  for root in skillRoots workdir do
    unless ← root.isDir do continue
    let entries ← try root.readDir catch _ => pure #[]
    for e in entries.qsort (fun a b => entryLt a.fileName b.fileName) do
      let md := e.path / "SKILL.md"
      unless ← md.pathExists do continue
      let some (n, desc) := parseFrontmatter (← IO.FS.readFile md) | continue
      let real ← try IO.FS.realPath e.path catch _ => pure e.path
      found := found.push { name := n, description := desc, dir := real, mount := mountOf n }
  pure (stack found.toList).toArray

/-- The text appended to the system prompt: stacked AGENTS.md files, then the skill listing (`LungSpec.Instructions.render`). -/
def render (agents : Array System.FilePath) (skills : Array Skill) : IO String := do
  pure (LungSpec.Instructions.render (← agents.toList.mapM fun f => do pure (f.toString, ← IO.FS.readFile f)) skills.toList)

/-- The instructions an agent starts with, stacked in the system text: the AGENTS.md files along the path tree (outermost first) and, when
the agent works in a workspace, the skills found along it (the closest wins). `LUNG_ORIENT=0` turns it off. -/
def orientation (workdir : Option String) (withSkills : Bool) : IO String := do
  if off (← IO.getEnv "LUNG_ORIENT") then return ""
  let along ← match workdir with
    | some w => agentsFiles w
    | none => pure #[]
  let extras ← ((← IO.getEnv "LUNG_ORIENT_FILES").getD "").splitOn ":" |>.mapM fun (f : String) => do
    pure (f, !f.isEmpty && (← System.FilePath.pathExists f))
  let agents := (withExtras (along.toList.map (·.toString)) extras).map System.FilePath.mk
  let skills ← match workdir with
    | some w => if withSkills then discoverSkills w else pure #[]
    | none => pure #[]
  render agents.toArray skills

/-! ## The conformance suite -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[instructions conformance] FAILED: {what}"
    pure c
  ok := (← chk "a plain frontmatter is read" (parseFrontmatter "---\nname: a\ndescription: plain\n---\nbody" == some ("a", "plain"))) && ok
  ok := (← chk "a folded description is joined" (parseFrontmatter "---\nname: b\ndescription: >-\n  folded beta\n  description\n---\n" == some ("b", "folded beta description"))) && ok
  ok := (← chk "a quoted description is unquoted" (parseFrontmatter "---\nname: g\ndescription: \"quoted gamma\"\n---\n" == some ("g", "quoted gamma"))) && ok
  ok := (← chk "no frontmatter is not a skill" (parseFrontmatter "just text").isNone) && ok
  ok := (← chk "a skill without a description is not a skill" (parseFrontmatter "---\nname: x\n---\n").isNone) && ok
  let root : System.FilePath := s!"/tmp/lung-instr-{← IO.monoNanosNow}"
  for sub in ["proj/sub", ".agents/skills/alpha", ".agents/skills/beta", "proj/.agents/skills/alpha", "proj/.claude/skills/gamma"] do IO.FS.createDirAll (root / sub)
  IO.FS.writeFile (root / "AGENTS.md") "OUTER-RULE"; IO.FS.writeFile (root / "proj" / "AGENTS.md") "INNER-RULE"; IO.FS.writeFile (root / "proj" / "sub" / "AGENTS.md") "NESTED-RULE"
  IO.FS.writeFile (root / ".agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: outer alpha\n---\nbody"
  IO.FS.writeFile (root / ".agents/skills/beta/SKILL.md") "---\nname: beta\ndescription: >-\n  folded beta\n  description\n---\nbody"
  IO.FS.writeFile (root / "proj/.agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: inner alpha wins\n---\nbody"
  IO.FS.writeFile (root / "proj/.claude/skills/gamma/SKILL.md") "---\nname: gamma\ndescription: \"quoted gamma\"\n---\nbody"
  let agents ← agentsFiles (root / "proj")
  ok := (← chk "AGENTS.md files are stacked outermost first, and a nested one below the workspace is not preloaded"
    (agents.toList.map (·.toString) == [(root / "AGENTS.md").toString, (root / "proj" / "AGENTS.md").toString])) && ok
  let skills ← discoverSkills (root / "proj")
  let desc (n : String) := (skills.find? (·.name == n)).map (·.description)
  ok := (← chk "skills are discovered along the path (.agents and .claude)" (skills.size == 3 && desc "beta" == some "folded beta description" && desc "gamma" == some "quoted gamma")) && ok
  ok := (← chk "a skill found closer to the workspace replaces the outer one of the same name" (desc "alpha" == some "inner alpha wins")) && ok
  let text ← render agents skills
  ok := (← chk "the rendered text carries the rules outermost first and each skill's jail location" (
    (match text.splitOn "OUTER-RULE", text.splitOn "INNER-RULE" with | [a, _], [b, _] => a.length < b.length | _, _ => false) &&
    text.contains "/tmp/skills/alpha/SKILL.md" && !text.contains "NESTED-RULE" && !text.contains "outer alpha")) && ok
  if ok then IO.println "instructions conformance: AGENTS.md stacked outermost first, skills discovered along the path (closest wins), frontmatter forms read: ok"; return 0
  else return 1

end Lung.Instructions
