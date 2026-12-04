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

/-- Every `AGENTS.md` on the path from the root down to `workdir`, outermost first (`LungSpec.InstructionsPlan.agentsFilesM`). -/
def agentsFiles (workdir : System.FilePath) : IO (Array System.FilePath) :=
  agentsFilesM (·.pathExists) workdir

/-- Skills FOUND from `workdir`, as written (`LungSpec.InstructionsPlan.foundSkillsM`). -/
def foundSkills (workdir : System.FilePath) (noSkills : Bool := false) : IO (Array Skill) :=
  foundSkillsM (·.isDir)
    (fun root => do return (← try root.readDir catch _ => pure #[]).toList.map (·.fileName)) -- determinism-ok: `LungSpec.InstructionsPlan.skillsIn` reads a directory in file-name order (`skillsIn_sorted`)
    (·.pathExists) IO.FS.readFile
    (fun p => try IO.FS.realPath p catch _ => pure p)
    noSkills workdir

/-- The text appended to the system prompt: stacked AGENTS.md files, then the skill listing (`LungSpec.InstructionsPlan.renderM`). -/
def render (agents : Array System.FilePath) (found : Array Skill) : IO String :=
  renderM IO.FS.readFile agents found

/-- The instructions an agent starts with, stacked in the system text (`LungSpec.InstructionsPlan.orientationM`). -/
def orientation (workdir : Option String) (withSkills : Bool) (noOrient : Bool := false) (noSkills : Bool := false) : IO String :=
  orientationM (fun k => IO.getEnv k) (·.pathExists) agentsFiles (foundSkills · noSkills) render noOrient workdir withSkills

end Lung.Instructions
