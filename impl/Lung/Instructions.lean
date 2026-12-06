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
read-only at `/tmp/skills/<name>` and that is the location the agent is given.

Orchestration of `agentsFiles`, `foundSkills`, `render`, and `orientation` lives in `LungSpec.InstructionsPlan`;
this module binds OS filesystem and environment ports. -/

namespace Lung.Instructions
open LungSpec.Instructions LungSpec.InstructionsPlan

private abbrev hooks : InstructionHooks IO :=
  mkInstructionHooks
    System.FilePath.pathExists
    System.FilePath.isDir
    System.FilePath.readDir
    IO.FS.DirEntry.fileName
    IO.FS.readFile
    IO.FS.realPath
    IO.getEnv

/-- Every `AGENTS.md` on the path from the root down to `workdir`, outermost first (`LungSpec.InstructionsPlan.agentsFilesH`). -/
abbrev agentsFiles : System.FilePath → IO (Array System.FilePath) :=
  agentsFilesH hooks

/-- Skills FOUND from `workdir`, as written (`LungSpec.InstructionsPlan.foundSkillsH`). -/
abbrev foundSkills (workdir : System.FilePath) (noSkills : Bool := false) : IO (Array Skill) :=
  foundSkillsH hooks workdir noSkills

/-- The text appended to the system prompt: stacked AGENTS.md files, then the skill listing (`LungSpec.InstructionsPlan.renderH`). -/
abbrev render : Array System.FilePath → Array Skill → IO String :=
  renderH hooks

/-- The instructions an agent starts with, stacked in the system text (`LungSpec.InstructionsPlan.orientationH`). -/
abbrev orientation (workdir : Option String) (withSkills : Bool) (noOrient : Bool := false) (noSkills : Bool := false) : IO String :=
  orientationH hooks workdir withSkills noOrient noSkills

end Lung.Instructions
