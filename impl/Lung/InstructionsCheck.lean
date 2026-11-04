import Lung.Instructions
/-! # The instructions, pinned against the code they replaced (decision 0007: the deciding code moved into the spec)

`LungSpec.Instructions` decides the path chain, the frontmatter, which skill keeps a name and the text. The theorems say it is well formed (outermost first,
non-empty name and description, closest wins). They do not say it behaves as the handler did, and the agent's system prompt must stay byte for byte what it was
(prompt-cache coherence, decision 0002). This suite keeps a verbatim copy of the old code (`old*`: test code, not part of what `lung-agent` executes) and
compares it with the live code over EVERY frontmatter of up to four lines drawn from the forms in use, over odd and deep paths, and end to end over a
directory tree with the real reads. -/
namespace Lung.InstructionsCheck
open LungSpec.Instructions

def oldPathChain (p : System.FilePath) : List System.FilePath :=
  let rec up (q : System.FilePath) (fuel : Nat) (acc : List System.FilePath) : List System.FilePath :=
    match fuel with
    | 0 => acc
    | f + 1 => match q.parent with
      | some par => if par == q then q :: acc else up par f (q :: acc)
      | none => q :: acc
  up p 64 []

def oldParseFrontmatter (text : String) : Option (String × String) := Id.run do
  let ls := text.splitOn "\n"
  unless (ls.head?.map (·.trimAscii.toString)) == some "---" do return none
  let body := (ls.drop 1).takeWhile fun l => l.trimAscii.toString != "---"
  let mut name := ""
  let mut desc := ""
  let mut cur : Option String := none
  for l in body do
    let isIndented := l.startsWith " " || l.startsWith "\t"
    if !isIndented && l.contains ':' then
      let k := (l.splitOn ":").head!.trimAscii.toString
      let v := (":".intercalate ((l.splitOn ":").drop 1)).trimAscii.toString
      cur := some k
      let unq (x : String) : String :=
        if x.length ≥ 2 && ((x.startsWith "\"" && x.endsWith "\"") || (x.startsWith "'" && x.endsWith "'")) then ((x.drop 1).dropEnd 1).toString else x
      let v := if v == ">" || v == ">-" || v == "|" || v == "|-" then "" else unq v
      if k == "name" then name := v
      else if k == "description" then desc := v
    else if isIndented && cur == some "description" then
      desc := (if desc.isEmpty then "" else desc ++ " ") ++ l.trimAscii.toString
    else if isIndented && cur == some "name" then
      name := name ++ l.trimAscii.toString
  if name.isEmpty || desc.isEmpty then none else some (name, desc)

def oldAgentsFiles (workdir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for d in oldPathChain workdir do
    let f := d / "AGENTS.md"
    if ← f.pathExists then out := out.push f
  pure out

def oldDiscoverSkills (workdir : System.FilePath) : IO (Array Skill) := do
  if (← IO.getEnv "LUNG_SKILLS") == some "0" then return #[]
  let mut found : Array Skill := #[]
  for d in oldPathChain workdir do
    for sub in [".agents/skills", ".claude/skills"] do
      let root := d / sub
      unless ← root.isDir do continue
      let entries ← try root.readDir catch _ => pure #[]
      for e in entries.qsort (fun a b => a.fileName < b.fileName) do
        let md := e.path / "SKILL.md"
        unless ← md.pathExists do continue
        let some (n, desc) := oldParseFrontmatter (← IO.FS.readFile md) | continue
        let real ← try IO.FS.realPath e.path catch _ => pure e.path
        found := (found.filter (·.name != n)).push { name := n, description := desc, dir := real, mount := s!"/tmp/skills/{n}" }
  pure found

def oldRender (agents : Array System.FilePath) (skills : Array Skill) : IO String := do
  let mut out := ""
  if !agents.isEmpty then
    out := out ++ "\n\n---\nINSTRUCTIONS FROM THE OWNERS OF THIS WORKSPACE (AGENTS.md files, outermost first; the later, more specific ones win where they differ). They bind you: where they conflict with the task, follow them and say so.\n"
    for f in agents do
      out := out ++ s!"\n### {f}\n\n" ++ (← IO.FS.readFile f) ++ "\n"
  if !skills.isEmpty then
    out := out ++ "\n\n---\nSKILLS. Specialised instructions you can load when the task matches one: read its SKILL.md first (for example `print(read('" ++ (skills[0]!.mount) ++ "/SKILL.md'))`), then follow it; paths inside a skill are relative to its own directory. Only the name and description are shown here.\n\n"
    for s in skills do
      out := out ++ s!"- {s.name}: {s.description}\n  location: {s.mount}/SKILL.md\n"
  pure out

def oldOrientation (workdir : Option String) (withSkills : Bool) : IO String := do
  if (← IO.getEnv "LUNG_ORIENT") == some "0" then return ""
  let mut agents : Array System.FilePath := #[]
  if let some w := workdir then agents ← oldAgentsFiles w
  for f in ((← IO.getEnv "LUNG_ORIENT_FILES").getD "").splitOn ":" do
    if !f.isEmpty && (← System.FilePath.pathExists f) && !agents.contains f then agents := agents.push f
  let skills ← match workdir with
    | some w => if withSkills then oldDiscoverSkills w else pure #[]
    | none => pure #[]
  oldRender agents skills

/-- The lines a frontmatter is drawn from: every form the skills in use take, and the ones that break a naive reader. -/
def lineAlphabet : List String :=
  ["name: a", "name: \"q\"", "name:", "description: plain", "description: >-", "description: |", "  folded one", "\tfolded two", "other: x: y", "---", " ---", "", "description: 'sq'", "  - item"]

def frontmatters : List String :=
  let rec seqs : Nat → List (List String)
    | 0 => [[]]
    | n + 1 => [] :: ((seqs n).flatMap fun s => lineAlphabet.map (· :: s))
  let heads := ["---", " --- ", "--", "", "name: a", "---\r"]
  (heads.flatMap fun h => (seqs (if h == "---" then 4 else 2)).map fun body => "\n".intercalate (h :: body)) ++ ["", "---", "---\n", "\n---\nname: a\ndescription: b\n---"]

def paths : List String :=
  ["/", "", ".", "..", "a", "a/b", "/a", "/a/b/c", "/a//b", "/a/b/", "a/./b", "/a/../b", "../x/y", "/home/dt/.treehouse/lung-73c18f/6/lung",
   "/" ++ "/".intercalate ((List.range 70).map fun i => s!"d{i}"), "/" ++ "/".intercalate ((List.range 64).map fun i => s!"d{i}"), "/" ++ "/".intercalate ((List.range 65).map fun i => s!"d{i}")]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut some_ := 0
  for t in frontmatters do
    let a := oldParseFrontmatter t
    if a.isSome then some_ := some_ + 1
    if a != parseFrontmatter t then
      bad := bad + 1
      if bad ≤ 3 then IO.eprintln s!"[instructions check] frontmatter differs on {repr t}: old {repr a}, new {repr (parseFrontmatter t)}"
  let degenerate := some_ == 0 || some_ == frontmatters.length
  if degenerate then IO.eprintln s!"[instructions check] FAILED: the enumeration is degenerate ({some_}/{frontmatters.length} accepted)"
  for p in paths do
    if oldPathChain p != pathChain p then bad := bad + 1; IO.eprintln s!"[instructions check] path chain differs on {p}"
  -- end to end: the same tree through the old and the new reads
  let root : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instrcheck-{← IO.monoNanosNow}"
  for sub in ["proj/sub", ".agents/skills/alpha", ".agents/skills/beta", ".agents/skills/zed", "proj/.agents/skills/alpha", "proj/.claude/skills/gamma", "proj/.claude/skills/alpha", ".claude/skills/beta", "proj/.agents/skills/nofm"] do
    IO.FS.createDirAll (root / sub)
  IO.FS.writeFile (root / "AGENTS.md") "OUTER-RULE"; IO.FS.writeFile (root / "proj" / "AGENTS.md") "INNER-RULE"; IO.FS.writeFile (root / "proj" / "sub" / "AGENTS.md") "NESTED-RULE"
  IO.FS.writeFile (root / "extra.md") "EXTRA-RULE"
  IO.FS.writeFile (root / ".agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: outer alpha\n---\nbody"
  IO.FS.writeFile (root / ".agents/skills/beta/SKILL.md") "---\nname: beta\ndescription: >-\n  folded beta\n  description\n---\nbody"
  IO.FS.writeFile (root / ".agents/skills/zed/SKILL.md") "---\nname: zed\ndescription: z\n---\n"
  IO.FS.writeFile (root / ".claude/skills/beta/SKILL.md") "---\nname: beta\ndescription: claude beta\n---\n"
  IO.FS.writeFile (root / "proj/.agents/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: inner alpha wins\n---\nbody"
  IO.FS.writeFile (root / "proj/.claude/skills/alpha/SKILL.md") "---\nname: alpha\ndescription: claude alpha is closest\n---\nbody"
  IO.FS.writeFile (root / "proj/.claude/skills/gamma/SKILL.md") "---\nname: gamma\ndescription: \"quoted gamma\"\n---\nbody"
  IO.FS.writeFile (root / "proj/.agents/skills/nofm/SKILL.md") "no frontmatter"
  let work := root / "proj"
  let skillStr (xs : Array Skill) := xs.toList.map fun s => s!"{s.name}|{s.description}|{s.dir}|{s.mount}"
  if skillStr (← oldDiscoverSkills work) != skillStr (LungSpec.Instructions.skillsOf (← Lung.Instructions.foundSkills work).toList).1.toArray then bad := bad + 1; IO.eprintln "[instructions check] discovered skills differ"
  if (← oldAgentsFiles work) != (← Lung.Instructions.agentsFiles work) then bad := bad + 1; IO.eprintln "[instructions check] AGENTS.md files differ"
  for (w, sk) in [(some work.toString, true), (some work.toString, false), (some (work / "sub").toString, true), (none, true)] do
    if (← oldOrientation w sk) != (← Lung.Instructions.orientation w sk) then bad := bad + 1; IO.eprintln s!"[instructions check] orientation differs for {w} {sk}"
  let ok := bad == 0 && !degenerate
  IO.eprintln s!"[instructions check] {frontmatters.length} frontmatters ({some_} accepted), {paths.length} paths, one tree: {if ok then "identical to the code they replaced" else "FAILED"}"
  return if ok then 0 else 1

end Lung.InstructionsCheck
