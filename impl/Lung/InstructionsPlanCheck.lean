import LungSpec
/-! # Finding the instructions as `Instructions.lean` decided it before the spec did (`LungSpec.InstructionsPlan`)

The theorems say a switch is off exactly at `0`, an entry is a skill when it has a `SKILL.md` with a frontmatter, a directory's skills are read by name and none is invented. They do not
say the order, the names and the mounts are those of `foundSkills` and `orientation` as they stood. This suite writes the old choosing out (`old*`: the oracle, over what the reads
returned instead of over the disk) and compares the spec with it over directories of every shape the scan meets; `Lung.InstructionsCheck` does the same over a real tree through the
live handler. Test code: not part of what `lung-agent` executes. -/
namespace Lung.InstructionsPlanCheck
open LungSpec.Instructions LungSpec.InstructionsPlan

/-- `foundSkills` as it was, over what its reads returned: the directories scanned in order, each entry's name, `SKILL.md` text and real path. -/
def oldFound (skillsEnv : Option String) (dirs : List (List Probe)) : List Skill := Id.run do
  if off skillsEnv then return []
  let mut found : Array Skill := #[]
  for ps in dirs do
    for (_, md, real) in ps.toArray.qsort (fun a b => entryLt a.1 b.1) do
      let some text := md | continue
      let some (n, desc) := parseFrontmatter text | continue
      found := found.push { name := n, description := desc, dir := real, mount := mountOf n }
  pure found.toList

/-- `orientation`'s choosing as it was: none when off; else the workspace, whether its skills are listed, the extra files. -/
def oldOrient (orientEnv filesEnv : Option String) (workdir : Option String) (withSkills : Bool) : Option (Option String × Bool × List String) :=
  if orientEnv == some "0" then none
  else some (workdir, workdir.isSome && withSkills, (filesEnv.getD "").splitOn ":")

def sameSkill (a b : Skill) : Bool := a.name == b.name && a.description == b.description && a.dir == b.dir && a.mount == b.mount

def sameSkills (a b : List Skill) : Bool := a.length == b.length && (a.zip b).all fun (x, y) => sameSkill x y

def fm (n d : String) : String := s!"---\nname: {n}\ndescription: {d}\n---\nbody"

/-- Directories of every shape: empty, entries in no order, entries without a file, with a bad frontmatter, with names that need not be safe, several directories. -/
def dirsList : List (List (List Probe)) :=
  [ [], [[]], [[], []],
    [[("b", some (fm "b" "bee"), "/real/b"), ("a", some (fm "a" "ay"), "/real/a")]],
    [[("c", none, "/real/c"), ("a", some "no frontmatter", "/real/a"), ("b", some (fm "b" "bee"), "/real/b")]],
    [[("z", some (fm "z" "zed"), "/r/z")], [("a", some (fm "a" "ay"), "/r2/a"), ("m", some (fm "m" "em"), "/r2/m")], [("z", some (fm "z" "closest"), "/r3/z")]],
    [[("evil", some (fm "../etc" "x"), "/r/evil"), ("dot", some (fm "." "x"), "/r/dot"), ("ok", some (fm "ok" "fine"), "/r/ok")]],
    [[("B", some (fm "B" "upper"), "/r/B"), ("a", some (fm "a" "lower"), "/r/a"), ("_", some (fm "_" "under"), "/r/_"), ("0", some (fm "0" "zero"), "/r/0")]],
    [[("same", some (fm "n1" "d1"), "/r/same1")], [("same", some (fm "n1" "d2"), "/r/same2")]] ]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let fail (s : String) : IO Unit := IO.eprintln s!"[instructions plan] {s}"
  for dirs in dirsList do for e in [none, some "0", some "1", some "", some "00"] do
    n := n + 1
    if !sameSkills (oldFound e dirs) (if off e then [] else found dirs) then fail s!"found {e} over {dirs.length} directories: differs"; bad := bad + 1
  for w in ["/", "/a/b/c", "/home/dt/proj", ".", "a"] do for e in [none, some "0", some "1"] do
    n := n + 1
    if scanRoots e w != (if e == some "0" then [] else (oldFoundRoots w)) then fail s!"scanRoots {e} {w}: differs"; bad := bad + 1
  for o in [none, some "0", some "1", some ""] do for f in [none, some "", some "a", some "a:b", some "a::b:", some ":"] do
    for w in [none, some "/w"] do for s in [false, true] do
      n := n + 1
      let old := oldOrient o f w s
      let new := (plan o f w s).map fun p => (p.workdir, p.skillsFor.isSome, p.extraFiles)
      if old != new then fail s!"orient {o} {f} {w} {s}: differs"; bad := bad + 1
      if let some p := plan o f w s then
        if p.skillsFor != (if s then w else none) then fail "the workspace of the skills changed"; bad := bad + 1
  if bad == 0 then IO.println s!"instructions plan: the scan, the skills of each directory and the text's plan match the code they replaced on {n} cases: ok"
  return if bad == 0 then 0 else 1
where
  oldFoundRoots (w : System.FilePath) : List System.FilePath :=
    (oldChain w).flatMap fun d => [".agents/skills", ".claude/skills"].map fun sub => d / System.FilePath.mk sub
  oldChain (p : System.FilePath) : List System.FilePath :=
    let rec up (q : System.FilePath) (fuel : Nat) (acc : List System.FilePath) : List System.FilePath :=
      match fuel with
      | 0 => acc
      | f + 1 => match q.parent with
        | some par => if par == q then q :: acc else up par f (q :: acc)
        | none => q :: acc
    up p 64 []

end Lung.InstructionsPlanCheck
