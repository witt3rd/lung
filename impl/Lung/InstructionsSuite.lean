import Lung.Instructions
/-! # The instructions' conformance suite

Kept out of `Lung/Instructions.lean`: a suite's literals are closed terms the module initializes at startup in every `lung-agent`, and each one costs the agent page faults (the footprint gate's m5)
for a test it never runs. -/
namespace Lung.InstructionsSuite
open Lung.Instructions LungSpec.Instructions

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
  -- `agentsFiles` and `foundSkills` read every file on the path from `/` down (by design: `~/AGENTS.md`, `~/.agents/skills`): when TMPDIR is under $HOME they also see the machine's own. This suite judges only what is under its own root.
  let rootReal ← IO.FS.realPath root
  let under (base p : System.FilePath) := base.components.isPrefixOf p.components
  let found (w : System.FilePath) : IO (Array Skill) := do pure ((← foundSkills w).filter (under rootReal ·.dir))
  let agents := (← agentsFiles (root / "proj")).filter (under root)
  ok := (← chk "AGENTS.md files are stacked outermost first, and a nested one below the workspace is not preloaded"
    (agents.toList.map (·.toString) == [(root / "AGENTS.md").toString, (root / "proj" / "AGENTS.md").toString])) && ok
  let skills := (skillsOf (← found (root / "proj")).toList).1.toArray
  let desc (n : String) := (skills.find? (·.name == n)).map (·.description)
  ok := (← chk "skills are discovered along the path (.agents and .claude)" (skills.size == 3 && desc "beta" == some "folded beta description" && desc "gamma" == some "quoted gamma")) && ok
  ok := (← chk "a skill found closer to the workspace replaces the outer one of the same name" (desc "alpha" == some "inner alpha wins")) && ok
  let text ← render agents skills
  ok := (← chk "the rendered text carries the rules outermost first and each skill's jail location" (
    (match text.splitOn "OUTER-RULE", text.splitOn "INNER-RULE" with | [a, _], [b, _] => a.length < b.length | _, _ => false) &&
    text.contains "/tmp/skills/alpha/SKILL.md" && !text.contains "NESTED-RULE" && !text.contains "outer alpha")) && ok
  ok := (← chk "a tree with only safe names refuses nothing and the text says nothing of refusals" ((skillsOf (← found (root / "proj")).toList).2.isEmpty && !text.contains "REFUSED")) && ok
  -- hostile names (repo-controlled text that would become a mount target): refused, typed, named in the text, never listed
  for (dir, name) in [("evil1", "../etc"), ("evil2", "a/b"), ("evil3", "."), ("evil4", "x\x00y")] do
    IO.FS.createDirAll (root / "proj/.agents/skills" / dir)
    IO.FS.writeFile (root / "proj/.agents/skills" / dir / "SKILL.md") s!"---\nname: {name}\ndescription: hostile\n---\n"
  let (skills2l, refused) := skillsOf (← found (root / "proj")).toList
  let skills2 := skills2l.toArray
  ok := (← chk "skill names that are not safe are refused, typed (not rewritten into safe ones)"
    (refused.length == 4 && refused.all (fun | .unsafeName n => n == "../etc" || n == "a/b" || n == "." || n == "x\x00y") && skills2.size == skills.size && skills2.all (LungSpec.Jail.safeComponent ·.name))) && ok
  let text2 ← render agents (← found (root / "proj"))
  ok := (← chk "the refusals are named in the system text (journaled), quoted" (text2.contains "SKILLS REFUSED" && text2.contains "\"../etc\"" && text2.contains "\"a/b\"" && !text2.contains "/tmp/skills/../etc")) && ok
  ok := (← chk "the text without refusals is byte for byte the text it was" (text2.startsWith text)) && ok
  if ok then IO.println "instructions conformance: AGENTS.md stacked outermost first, skills discovered along the path (closest wins), frontmatter forms read: ok"; return 0
  else return 1

end Lung.InstructionsSuite
