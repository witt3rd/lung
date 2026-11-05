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
    for e in (← try root.readDir catch _ => pure #[]) do   -- determinism-ok: `LungSpec.InstructionsPlan.skillsIn` reads a directory in file-name order (`skillsIn_sorted`)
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

end Lung.Instructions
