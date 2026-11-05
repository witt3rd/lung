import LungSpec.Instructions
import LungSpec.InstructionsPlan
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

/-- Skills FOUND from `workdir`, as written: the directories of `LungSpec.InstructionsPlan.scanRoots` (none when `LUNG_SKILLS=0`) in order, each entry's `SKILL.md` text and real directory
read; the spec decides which entry is a skill and how it is read (`found`: `parseFrontmatter`, the mount, the order of a directory). NOT yet fit to mount: `skillsOf` decides which of them may be
mounted and listed (`vet`: the name must be one safe path component, the others are refused) and which keeps a name (`stack`: the closest wins); every caller goes through it. -/
def foundSkills (workdir : System.FilePath) : IO (Array Skill) := do
  let mut dirs : List (List LungSpec.InstructionsPlan.Probe) := []
  for root in LungSpec.InstructionsPlan.scanRoots (← IO.getEnv "LUNG_SKILLS") workdir do
    unless ← root.isDir do continue
    let mut probes : List LungSpec.InstructionsPlan.Probe := []
    for e in (← try root.readDir catch _ => pure #[]) do
      let md := e.path / "SKILL.md"
      let text ← if ← md.pathExists then some <$> IO.FS.readFile md else pure none
      let real ← if text.isSome then (try IO.FS.realPath e.path catch _ => pure e.path) else pure e.path
      probes := (e.fileName, text, real) :: probes
    dirs := dirs ++ [probes]
  pure (LungSpec.InstructionsPlan.found dirs).toArray

/-- The text appended to the system prompt: stacked AGENTS.md files, then the skill listing (`LungSpec.Instructions.render`). -/
def render (agents : Array System.FilePath) (found : Array Skill) : IO String := do
  pure (textOf (← agents.toList.mapM fun f => do pure (f.toString, ← IO.FS.readFile f)) found.toList)

/-- The instructions an agent starts with, stacked in the system text: the AGENTS.md files along the path tree (outermost first) and, when
the agent works in a workspace, the skills found along it (the closest wins). Whether, from which workspace and with which extra files is `LungSpec.InstructionsPlan.plan`
(`LUNG_ORIENT=0` turns it off); this reads and renders. -/
def orientation (workdir : Option String) (withSkills : Bool) : IO String := do
  let some o := LungSpec.InstructionsPlan.plan (← IO.getEnv "LUNG_ORIENT") (← IO.getEnv "LUNG_ORIENT_FILES") workdir withSkills | return ""
  let along ← match o.workdir with
    | some w => agentsFiles w
    | none => pure #[]
  let extras ← o.extraFiles.mapM fun (f : String) => do pure (f, ← System.FilePath.pathExists f)
  let agents := (withExtras (along.toList.map (·.toString)) extras).map System.FilePath.mk
  let skills ← match o.skillsFor with
    | some w => foundSkills w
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
  let root : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instr-{← IO.monoNanosNow}"
  for sub in ["proj/sub", ".agents/skills/alpha", ".agents/skills/beta", "proj/.agents/skills/alpha", "proj/.claude/skills/gamma"] do IO.FS.createDirAll (root / sub)
  IO.FS.writeFile (root / "AGENTS.md") "OUTER-RULE"; IO.FS.writeFile (root / "proj" / "AGENTS.md") "INNER-RULE"; IO.FS.writeFile (root / "proj" / "sub" / "AGENTS.md") "NESTED-RULE"
  IO.FS.writeFile (root / ".agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: outer alpha\n---\nbody"
  IO.FS.writeFile (root / ".agents/skills/beta/SKILL.md") "---\nname: beta\ndescription: >-\n  folded beta\n  description\n---\nbody"
  IO.FS.writeFile (root / "proj/.agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: inner alpha wins\n---\nbody"
  IO.FS.writeFile (root / "proj/.claude/skills/gamma/SKILL.md") "---\nname: gamma\ndescription: \"quoted gamma\"\n---\nbody"
  let agents ← agentsFiles (root / "proj")
  ok := (← chk "AGENTS.md files are stacked outermost first, and a nested one below the workspace is not preloaded"
    (agents.toList.map (·.toString) == [(root / "AGENTS.md").toString, (root / "proj" / "AGENTS.md").toString])) && ok
  let skills := (skillsOf (← foundSkills (root / "proj")).toList).1.toArray
  let desc (n : String) := (skills.find? (·.name == n)).map (·.description)
  ok := (← chk "skills are discovered along the path (.agents and .claude)" (skills.size == 3 && desc "beta" == some "folded beta description" && desc "gamma" == some "quoted gamma")) && ok
  ok := (← chk "a skill found closer to the workspace replaces the outer one of the same name" (desc "alpha" == some "inner alpha wins")) && ok
  let text ← render agents skills
  ok := (← chk "the rendered text carries the rules outermost first and each skill's jail location" (
    (match text.splitOn "OUTER-RULE", text.splitOn "INNER-RULE" with | [a, _], [b, _] => a.length < b.length | _, _ => false) &&
    text.contains "/tmp/skills/alpha/SKILL.md" && !text.contains "NESTED-RULE" && !text.contains "outer alpha")) && ok
  ok := (← chk "a tree with only safe names refuses nothing and the text says nothing of refusals" ((skillsOf (← foundSkills (root / "proj")).toList).2.isEmpty && !text.contains "REFUSED")) && ok
  -- hostile names (repo-controlled text that would become a mount target): refused, typed, named in the text, never listed
  for (dir, name) in [("evil1", "../etc"), ("evil2", "a/b"), ("evil3", "."), ("evil4", "x\x00y")] do
    IO.FS.createDirAll (root / "proj/.agents/skills" / dir)
    IO.FS.writeFile (root / "proj/.agents/skills" / dir / "SKILL.md") s!"---\nname: {name}\ndescription: hostile\n---\n"
  let (skills2l, refused) := skillsOf (← foundSkills (root / "proj")).toList
  let skills2 := skills2l.toArray
  ok := (← chk "skill names that are not safe are refused, typed (not rewritten into safe ones)"
    (refused.length == 4 && refused.all (fun | .unsafeName n => n == "../etc" || n == "a/b" || n == "." || n == "x\x00y") && skills2.size == skills.size && skills2.all (LungSpec.Jail.safeComponent ·.name))) && ok
  let text2 ← render agents (← foundSkills (root / "proj"))
  ok := (← chk "the refusals are named in the system text (journaled), quoted" (text2.contains "SKILLS REFUSED" && text2.contains "\"../etc\"" && text2.contains "\"a/b\"" && !text2.contains "/tmp/skills/../etc")) && ok
  ok := (← chk "the text without refusals is byte for byte the text it was" (text2.startsWith text)) && ok
  if ok then IO.println "instructions conformance: AGENTS.md stacked outermost first, skills discovered along the path (closest wins), frontmatter forms read: ok"; return 0
  else return 1

end Lung.Instructions
