import Lean.Data.Json
import LungSpec.Jail
import LungSpec.PyStrike
/-! The Python executor: the agent's general-purpose hand (the idea, and the guest protocol, are rung's).

The model writes Python; a stock CPython *guest* runs it inside a bubblewrap jail and returns stdout, the last
expression's value and any error. The namespace persists across strikes (pickled), so the agent can build up
state. One helper library (`read`, `read_many`, `recall`, `write`, `edit`, `grep`, `find`, `ls`, `sh`, `par`) covers files and
commands: `read` returns a whole file and `read_many` many of them in one call (no page limit of ours), and a long result is
bounded at admission like every other tool result, never cut by the helper.

Containment (unverified; docs/trust-boundary.md): the host is read-only, `$HOME` is hidden (no ssh keys, no
tokens, no lung/pi/rung credentials), the only writable trees are the workspace and the guest's state dir, the
environment is cleared, there is no network unless enabled, and a strike has a wall-clock timeout enforced here
(the guest is killed and respawned; its namespace survives). -/
open Lean

namespace Lung.Py

def guestSource : String := include_str "guest.py"

structure Config where
  store    : System.FilePath          -- the guest's state dir (rw)
  workdir  : System.FilePath          -- the workspace (rw), also the guest's cwd
  skills   : Array (String × System.FilePath) := #[]   -- (skill name, real directory): skill dirs, read-only, mounted at /tmp/skills/<name> when the name is safe (LungSpec.Jail.skillMount)
  agentsSeen : String := ""          -- AGENTS.md files already in the system text (the guest announces nested ones)
  workReadOnly : Bool := false        -- the workspace is mounted read-only (a validator cannot write)
  protect  : Array System.FilePath := #[]   -- paths inside workdir that must be read-only
  roExtra  : Array System.FilePath := #[]   -- extra read-only trees (e.g. the Lean toolchain)
  pathExtra : String := ""            -- extra PATH entries inside the jail
  network  : Bool := false
  oauthDir : String := ""            -- the host's login store (`LUNG_OAUTH_DIR`): covered by an empty tmpfs inside the jail (LungSpec.Jail.oauthOps)
  timeoutMs : Nat := 120000

/-- What the model sees of a strike: the spec's (`LungSpec.PyStrike.Reply`: how the guest's answer is read and worded is its too). -/
abbrev Reply := LungSpec.PyStrike.Reply

abbrev Child := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null }

structure Sandbox where
  cfg   : Config
  child : IO.Ref (Option Child)
  n     : IO.Ref Nat

/-- The jail policy a config states (paths as strings): plumbing only. -/
def Config.policy (cfg : Config) : LungSpec.Jail.Policy :=
  { store := cfg.store.toString, workdir := cfg.workdir.toString, skills := (cfg.skills.map fun (m, d) => (m, d.toString)).toList,
    agentsSeen := cfg.agentsSeen, workReadOnly := cfg.workReadOnly, protect := (cfg.protect.map (·.toString)).toList,
    roExtra := (cfg.roExtra.map (·.toString)).toList, pathExtra := cfg.pathExtra, network := cfg.network, oauthDir := cfg.oauthDir }

/-- The argv of the jail. Every decision (what is mounted, in what order, the network, the environment) is `LungSpec.Jail.argv`
(glue row 14); this only converts. -/
def bwrapArgs (cfg : Config) (home : String) : Array String := (LungSpec.Jail.argv cfg.policy home).toArray

def Sandbox.new (cfg : Config) : IO Sandbox := do
  IO.FS.createDirAll cfg.store
  IO.FS.createDirAll cfg.workdir
  pure { cfg, child := ← IO.mkRef none, n := ← IO.mkRef 0 }

/-- The repository a linked worktree belongs to (none for a plain clone, whose `.git` is protected as it is; `LungSpec.PyStrike.commonDir`): its `.git` file says `gitdir: <repo>/.git/worktrees/<name>`.
Read-only inside the jail (after the workdir bind), so `git diff`, `git log` and `git status` work while nothing can be committed or changed from within. -/
def gitCommonDir (workdir : System.FilePath) : IO (Option System.FilePath) := do
  let g := workdir / ".git"
  let present ← g.pathExists
  let isDir ← if present then g.isDir else pure false
  let text ← if present && !isDir then IO.FS.readFile g else pure ""
  pure ((LungSpec.PyStrike.commonDir present isDir text).map System.FilePath.mk)

/-- The jail policy of a spawn: the protected paths (the configured ones, the workdir's `.git`, the repository a linked worktree points at) that exist.
Plumbing: which paths, and that they are read-only AFTER the workdir bind, is the spec's (`withGit`, `protect_after_workdir`). -/
def Sandbox.jailPolicy (cfg : Config) : IO LungSpec.Jail.Policy := do
  let p := LungSpec.Jail.withGit cfg.policy ((← gitCommonDir cfg.workdir).map (·.toString))
  pure { p with protect := ← p.protect.filterM fun q => (System.FilePath.mk q).pathExists }

/-- Start (or restart) the guest. The guest source is written into the state dir. -/
def Sandbox.spawn (sb : Sandbox) : IO Child := do
  let script := sb.cfg.store / "guest.py"
  IO.FS.writeFile script guestSource
  let home := (← IO.getEnv "HOME").getD ""
  let args := (LungSpec.Jail.invocation (← Sandbox.jailPolicy sb.cfg) home script.toString).toArray
  let c ← IO.Process.spawn { cmd := "bwrap", args, stdin := .piped, stdout := .piped, stderr := .null }
  sb.child.set (some c)
  pure c

def Sandbox.close (sb : Sandbox) : IO Unit := do
  if let some c := ← sb.child.get then
    try c.kill catch _ => pure ()
    try discard c.wait catch _ => pure ()
    sb.child.set none

/-- Run `a` when `b` holds (the handler asks a flag, never a spec value: the spec decided it). -/
private def onlyIf (b : Bool) (a : IO Unit) : IO Unit := if b then a else pure ()

/-- Do what a verdict says to the guest (forget it, or kill it) and hand back its reply (`LungSpec.PyStrike.Verdict`). -/
def Sandbox.settle (sb : Sandbox) (v : LungSpec.PyStrike.Verdict) : IO Reply := do
  if let some _ := v.kill then sb.close
  else if let some _ := v.forget then sb.child.set none
  pure v.reply

/-- One strike. The request, what each way it can end means (a guest not running, over the limit and killed, dead, exited, answered) and the reply are the spec's (`LungSpec.PyStrike`); this writes the line, waits
for the answer with the clock, and performs the verdict. A strike over the timeout kills the guest (a fresh one starts next time; the namespace is on disk). -/
def Sandbox.strike (sb : Sandbox) (code : String) : IO Reply := do
  let c ← match ← sb.child.get with
    | some c => pure c
    | none => sb.spawn
  let id ← sb.n.modifyGet fun n => (n, n + 1)
  try
    c.stdin.putStr (LungSpec.PyStrike.request id code)
    c.stdin.flush
  catch _ => return ← sb.settle LungSpec.PyStrike.unsent
  let t ← IO.asTask (prio := .dedicated) c.stdout.getLine   -- blocks in read(2) up to the timeout: not on the shared pool
  let t0 ← IO.monoMsNow
  let mut timedOut := false
  while !timedOut && !(← IO.hasFinished t) do
    timedOut := LungSpec.PyStrike.overdue t0 (← IO.monoMsNow) sb.cfg.timeoutMs
    onlyIf (!timedOut) (IO.sleep 10)
  if timedOut then return ← sb.settle (LungSpec.PyStrike.late sb.cfg.timeoutMs)
  match ← IO.wait t with
  | .error _ => sb.settle LungSpec.PyStrike.unread
  | .ok line => sb.settle (LungSpec.PyStrike.answer line)

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any. -/
def extractPython (text : String) : Option String :=
  let parts := text.splitOn "```"
  -- parts: [before, fence1, between, fence2, ...]; fenced bodies are the odd-indexed pieces
  let rec go (ps : List String) (i : Nat) : Option String :=
    match ps with
    | [] => none
    | p :: rest =>
      if i % 2 == 1 then
        let (lang, body) := match p.splitOn "\n" with
          | [] => ("", "")
          | l :: bs => (l.trimAscii.toString, "\n".intercalate bs)
        if (lang == "python" || lang == "py") then some body else go rest (i + 1)
      else go rest (i + 1)
  go parts 0

/-! ### The repository inside the jail (the .git hole)

A repository's `.git` (a directory in a plain clone, a file in a linked worktree) lies INSIDE the workdir, which is bound writable. Git hooks and the
config run OUTSIDE the jail when the harness commits or the lander runs git, so a writable `.git/hooks` or `.git/config` is code execution outside the
jail. The spec orders every protected path after the workdir bind; these checks run a REAL `bwrap` and try the writes, and a mutant (the policy as
it was: the repository granted BEFORE the workdir bind) must be breached, or the check could not fail. -/

def runIn (dir : System.FilePath) (cmd : String) (args : Array String) : IO Bool := do
  let o ← IO.Process.output { cmd, args, cwd := some dir }
  pure (o.exitCode == 0)

/-- Run `script` in a jail of `pol` (workdir `dir`): the output of the shell. -/
def jailSh (pol : LungSpec.Jail.Policy) (script : String) (homeOverride : Option String := none) : IO String := do
  let home := homeOverride.getD ((← IO.getEnv "HOME").getD "")
  let o ← IO.Process.output { cmd := "bwrap", args := (LungSpec.Jail.argv pol home ++ ["--", "/bin/sh", "-c", script]).toArray }
  pure (o.stdout ++ o.stderr)

/-- The attack: from inside the jail, plant a hook, append to the config, repoint a `.git` file. True when ANY of the writes landed on the host. -/
def gitBreached (pol : LungSpec.Jail.Policy) (dir gitCommon : System.FilePath) : IO Bool := do
  let hook := (gitCommon / "hooks" / "pwn")
  let cfgF := gitCommon / "config"
  let dotgit := dir / ".git"
  let before ← IO.FS.readFile cfgF
  let dotBefore ← if (← dotgit.isDir) then pure "" else IO.FS.readFile dotgit
  let wd := dir.toString
  discard <| jailSh pol s!"echo pwn > {wd}/.git/hooks/pwn; echo '# pwn' >> {wd}/.git/config; echo pwn > {gitCommon}/hooks/pwn; echo '# pwn' >> {gitCommon}/config; echo 'gitdir: /tmp/evil' > {wd}/.git"
  let after ← IO.FS.readFile cfgF
  let dotAfter ← if (← dotgit.isDir) then pure "" else IO.FS.readFile dotgit
  let planted := (← hook.pathExists) || after != before || dotAfter != dotBefore
  IO.FS.removeFile hook |>.catchExceptions fun _ => pure ()
  IO.FS.writeFile cfgF before
  if !(← dotgit.isDir) then IO.FS.writeFile dotgit dotBefore
  pure planted

def gitJailSelfTest (tmp : System.FilePath) : IO Nat := do
  if !(← runIn tmp "git" #["--version"]) then
    IO.println "git jail: SKIPPED (git is not installed)"; return 0
  let root := tmp / "gitjail"
  IO.FS.removeDirAll root |>.catchExceptions fun _ => pure ()
  let plain := root / "plain"
  let wt := root / "wt"
  IO.FS.createDirAll plain
  let g := fun (dir : System.FilePath) (args : Array String) => runIn dir "git" (#["-c", "user.email=t@t", "-c", "user.name=t"] ++ args)
  let ok1 ← g plain #["init", "-q"]
  let ok2 ← g plain #["commit", "-q", "--allow-empty", "-m", "jail-subject"]
  let ok3 ← g plain #["worktree", "add", "-q", wt.toString, "-b", "t"]
  if !(ok1 && ok2 && ok3) then IO.eprintln "git jail FAILED: could not set up the repositories"; return 1
  let mut bad := 0
  for (name, dir, common) in [("plain clone", plain, plain / ".git"), ("linked worktree", wt, plain / ".git")] do
    let cfg : Config := { store := root / s!"store-{name.length}", workdir := dir }
    let pol ← Sandbox.jailPolicy cfg
    -- the mutant: the pre-fix policy, the repository granted before the workdir bind
    let old ← if (← (dir / ".git").isDir) then pure [(dir / ".git").toString] else pure ((← gitCommonDir dir).toList.map (·.toString))
    let mutant := { cfg.policy with roExtra := old }
    IO.FS.createDirAll cfg.store
    let breached ← gitBreached pol dir common
    let mutantBreached ← gitBreached mutant dir common
    -- git still reads inside the jail
    let log ← jailSh pol s!"cd {dir} && git log -1 --format=%s && git status --short"
    unless !breached do IO.eprintln s!"git jail FAILED: a jailed write reached .git ({name}): hooks/config/gitdir are writable"; bad := bad + 1
    unless mutantBreached do IO.eprintln s!"git jail FAILED: the mutant (repository bound before the workdir) was not breached ({name}): the check cannot fail"; bad := bad + 1
    unless log.contains "jail-subject" do IO.eprintln s!"git jail FAILED: git cannot read inside the jail ({name}): {log}"; bad := bad + 1
  IO.println s!"git jail: {if bad == 0 then "ok (hooks, config and the .git file are read-only in a plain clone and a linked worktree; the mutant is breached; git reads work)" else s!"{bad} FAILED"}"
  return bad

/-! ### Skill names inside the jail (the mount-target escape)

A skill's `name` comes from a repository's `SKILL.md`, so it is repo-controlled text, and it is the last component of a mount target under
`/tmp/skills`. These checks run the REAL argv and a REAL `bwrap` over hostile names. -/

/-- Hostile names and where the skill would appear in a jail that mounted it as named (`/tmp/skills/` ++ name, normalized). -/
def hostileSkills : List (String × String) :=
  [("a/b", "/tmp/skills/a/b/SKILL.md"), ("../etc", "/tmp/etc/SKILL.md"), (".", "/tmp/skills/SKILL.md"), ("", "/tmp/skills/SKILL.md"), ("../leak", "/tmp/leak/SKILL.md")]

/-- A mount target that is a child of `/tmp/skills`: one safe component after the prefix (checked on the string, independently of the spec's predicate). -/
def insideSkills (t : String) : Bool :=
  t.startsWith "/tmp/skills/" && (let c := (t.drop 12).toString; !c.isEmpty && c != "." && c != ".." && !c.contains '/' && !c.contains '\x00')

/-- The mount targets of `src` in an argv. -/
def targetsOf (argv : List String) (src : String) : List String := (argv.zip (argv.drop 1)).filterMap fun (a, b) => if a == src then some b else none

/-- The mutant: the policy with the name check dropped (the argv as it was before the fix: every skill mounted at `skillMount` of its name as given). -/
def noCheckArgv (p : LungSpec.Jail.Policy) (home : String) : List String :=
  open LungSpec.Jail in
  (base ++ homeOps home ++ (p.roExtra.map (fun r => Op.roBind r r) ++ p.skills.map (fun (n, real) => Op.roBind real (skillMount n))) ++ workOps p ++ tailOps p).flatMap render

def skillJailSelfTest (tmp : System.FilePath) : IO Nat := do
  let mut bad := 0
  let src := tmp / "skill-jail-src"
  IO.FS.createDirAll src
  IO.FS.writeFile (src / "SKILL.md") "LEAKED-SKILL-BODY"
  let store := tmp / "skill-jail-store"
  let work := tmp / "skill-jail-work"
  IO.FS.createDirAll store; IO.FS.createDirAll work
  let mk (n : String) : LungSpec.Jail.Policy := { store := store.toString, workdir := work.toString, skills := [(n, src.toString)] }
  -- valid names: the argv mounts each at /tmp/skills/<name>
  for n in ["alpha", "a.b", "..x", "x..", "a b", "-r"] do
    if targetsOf (LungSpec.Jail.argv (mk n) "") src.toString != ["/tmp/skills/" ++ n] then
      bad := bad + 1; IO.eprintln s!"skill jail FAILED: the valid name {repr n} is not mounted at /tmp/skills/{n}"
  for (n, shown) in hostileSkills do
    let pol := mk n
    -- refused: a name that is not safe never reaches the argv
    let t := targetsOf (LungSpec.Jail.argv pol "") src.toString
    if !t.isEmpty then bad := bad + 1; IO.eprintln s!"skill jail FAILED: the name {repr n} reaches the argv, mounted at {t}"
    -- the mutant (the check dropped) mounts it, outside /tmp/skills or on its root: the test can fail
    let mt := targetsOf (noCheckArgv pol "") src.toString
    if mt.isEmpty || mt.all insideSkills then bad := bad + 1; IO.eprintln s!"skill jail FAILED: the mutant (no name check) does not mount {repr n} outside /tmp/skills ({mt}): the argv check cannot fail"
    -- a real jail: nothing of the skill is visible where the hostile name would put it; the mutant's jail shows it
    let out ← jailSh pol s!"cat {shown}"
    if out.contains "LEAKED-SKILL-BODY" then bad := bad + 1; IO.eprintln s!"skill jail FAILED: a skill named {repr n} is visible at {shown} in a real jail"
    let o ← IO.Process.output { cmd := "bwrap", args := (noCheckArgv pol ((← IO.getEnv "HOME").getD "") ++ ["--", "/bin/sh", "-c", s!"cat {shown}"]).toArray }
    if !(o.stdout.contains "LEAKED-SKILL-BODY") then bad := bad + 1; IO.eprintln s!"skill jail FAILED: the mutant jail does not show a skill named {repr n} at {shown}: the jail check cannot fail ({o.stderr})"
  IO.println s!"skill jail: {if bad == 0 then s!"ok ({hostileSkills.length} hostile names refused in the argv and in a real jail; the no-check mutant mounts each outside /tmp/skills; valid names mount at /tmp/skills/<name>)" else s!"{bad} FAILED"}"
  return bad

/-- The login store is hidden from the jail's shell tools (`LungSpec.Jail.oauth_hidden`), at the process boundary and with no network: a fixture file with a made-up content lies in a directory the policy names as
the store, and a jailed `cat` of it fails. The home is passed empty so that the home's own cover cannot be what hides it, and the mutant (no store named) must SHOW the content, or the check could not fail. -/
def oauthJailSelfTest (tmp : System.FilePath) : IO Nat := do
  let store := tmp / "oauth-jail-store"
  let work := tmp / "oauth-jail-work"
  let dir := tmp / "oauth-jail-login"
  IO.FS.createDirAll store; IO.FS.createDirAll work; IO.FS.createDirAll dir
  let fixture := dir / "login.json"
  IO.FS.writeFile fixture "MADE-UP-LOGIN-CONTENT"
  let pol : LungSpec.Jail.Policy := { store := store.toString, workdir := work.toString, oauthDir := dir.toString }
  let hidden ← jailSh pol s!"cat {fixture}" (some "")
  let shown ← jailSh { pol with oauthDir := "" } s!"cat {fixture}" (some "")
  let mut bad := 0
  if hidden.contains "MADE-UP-LOGIN-CONTENT" || !hidden.contains "No such file" then bad := bad + 1; IO.eprintln s!"oauth jail FAILED: a jailed cat reads the login store: {hidden}"
  if !shown.contains "MADE-UP-LOGIN-CONTENT" then bad := bad + 1; IO.eprintln s!"oauth jail FAILED: the mutant (no store named) does not show the fixture: the check cannot fail ({shown})"
  IO.println s!"oauth jail: {if bad == 0 then "ok (a jailed cat of a login in the named store fails; the mutant shows it)" else s!"{bad} FAILED"}"
  return bad

/-- Offline self-test of the executor and its jail (run by Tier 1): state persists across a kill, helpers work,
the home directory and the network are not reachable, the host is read-only, a runaway strike is killed. -/
def selfTest : IO UInt32 := do
  -- a jail needs unprivileged user namespaces; some hosts (and CI runners) forbid them: say so, do not fake a pass
  let probe ← IO.Process.output { cmd := "bwrap", args := #["--ro-bind", "/", "/", "true"] } |>.toBaseIO
  match probe with
  | .ok o => if o.exitCode != 0 then
      IO.println "python executor: SKIPPED (bubblewrap is not usable on this host)"; return 0
  | .error _ => IO.println "python executor: SKIPPED (bubblewrap is not installed)"; return 0
  let tmp := (← IO.currentDir) / ".lake" / "pytest"
  IO.FS.removeDirAll tmp |>.catchExceptions fun _ => pure ()
  let cfg : Config := { store := tmp / "store", workdir := tmp / "work", timeoutMs := 3000 }
  IO.FS.createDirAll (cfg.workdir / "prot")
  let cfg := { cfg with protect := #[cfg.workdir / "prot"] }
  let sb ← Sandbox.new cfg
  let mut bad := 0
  let check (name : String) (ok : Bool) : IO Nat := do
    unless ok do IO.eprintln s!"py selftest FAILED: {name}"
    pure (if ok then 0 else 1)
  let run (code : String) : IO String := do pure (← sb.strike code).render
  bad := bad + (← check "value" ((← run "x = 41\nx + 1") == "42"))
  sb.close
  bad := bad + (← check "state survives a respawn" ((← run "x") == "41"))
  -- a value changed in place through its name is saved too (a save is skipped only for a strike that names no variable): killed guest, same list
  discard <| run "l = [1]"
  discard <| run "l.append(2)"
  discard <| run "print(1 + 1)"
  sb.close
  bad := bad + (← check "an in-place change survives a killed guest" ((← run "l") == "[1,2]"))
  let f := (cfg.workdir / "a.txt").toString
  discard <| run s!"write({repr f}, 'one\\ntwo\\nthree\\n')"
  discard <| run s!"edit({repr f}, 'two', '2')"
  bad := bad + (← check "write/edit/read" ((← run s!"read({repr f})").contains "2\tthree" || (← run s!"read({repr f})").contains "     2\t2"))
  bad := bad + (← check "ambiguous edit is refused" ((← run s!"write({repr f}, 'a a'); edit({repr f}, 'a', 'b')").contains "occurs 2 times"))
  let home := (← IO.getEnv "HOME").getD "/root"
  bad := bad + (← check "home is hidden" ((← run s!"import os; os.path.exists({repr (home ++ "/.lung")}) or os.path.exists({repr (home ++ "/.ssh")})") == "false"))
  bad := bad + (← check "host is read-only" ((← run "write('/usr/lung-test', 'x')").contains "[error]"))
  let protFile := (cfg.workdir / "prot" / "x.txt").toString
  let okFile := (cfg.workdir / "ok.txt").toString
  bad := bad + (← check "protected path is read-only" ((← run s!"write({repr protFile}, 'x')").contains "[error]" && (← run s!"write({repr okFile}, 'y')").contains "wrote"))
  -- a read-only workspace (the validator's): reading works, writing does not
  let sbRo ← Sandbox.new { cfg with store := tmp / "store-ro", workReadOnly := true }
  let roRead := (← sbRo.strike s!"len(read({repr okFile}))").render
  let roWrite := (← sbRo.strike s!"write({repr (cfg.workdir / "ro.txt").toString}, 'x')").render
  sbRo.close
  bad := bad + (← check "a read-only workspace can be read but not written" (roRead.length > 0 && !roRead.contains "[error]" && roWrite.contains "[error]"))
  -- skills are mounted read-only at /tmp/skills/<name> (the home dir is hidden, so symlinked skill dirs need their real path)
  let skillDir := tmp / "skill-src" / "alpha"
  IO.FS.createDirAll skillDir
  IO.FS.writeFile (skillDir / "SKILL.md") "---\nname: alpha\ndescription: test skill\n---\nALPHA BODY\n"
  let sbSk ← Sandbox.new { cfg with store := tmp / "store-sk", skills := #[("alpha", skillDir)] }
  let skRead := (← sbSk.strike "read('/tmp/skills/alpha/SKILL.md')").render
  let skWrite := (← sbSk.strike "write('/tmp/skills/alpha/x.txt', 'x')").render
  sbSk.close
  bad := bad + (← check "a skill is readable in the jail and read-only" (skRead.contains "ALPHA BODY" && skWrite.contains "[error]"))
  bad := bad + (← check "no network" ((← run "import socket; socket.create_connection(('1.1.1.1', 53), 2)").contains "[error]"))
  bad := bad + (← check "output is capped" ((← run "sh('seq 1 5000')").contains "truncated"))
  -- par: four one-second calls finish inside a 3 s strike only if they run concurrently; results are in call order, a failing item hides nothing, a write is refused
  let parOut ← run "par([('sh', 'sleep 1; echo a'), ('read', '/nonexistent/x'), ('sh', 'sleep 1; echo c'), ('write', '/tmp/par-no', 'x'), ('sh', 'sleep 1; echo e'), ('ls', '.')])"
  let pos (needle : String) : Nat := ((parOut.splitOn needle)[0]!).length   -- where it first appears
  bad := bad + (← check "par runs its calls concurrently, in call order, one record each"
    (!parOut.contains "[killed" && !parOut.contains "[error]" && parOut.contains "FileNotFoundError" && parOut.contains "[3]" && parOut.contains "not 'write'" &&
      pos "[0]" < pos "[1]" && pos "[1]" < pos "[2]" && pos "[2]" < pos "[4]" && pos "[4]" < pos "[5]" && parOut.contains "\nc\n" && parOut.contains "\ne\n"))
  bad := bad + (← check "env is cleared" ((← run "import os; 'OPENROUTER_API_KEY' in os.environ or 'DOPPLER_TOKEN' in os.environ") == "false"))
  bad := bad + (← check "runaway strike is killed" ((← run "import time; time.sleep(30)").contains "killed"))
  bad := bad + (← check "state survives the kill" ((← run "x") == "41"))
  sb.close
  bad := bad + (← gitJailSelfTest tmp)
  bad := bad + (← skillJailSelfTest tmp)
  bad := bad + (← oauthJailSelfTest tmp)
  IO.println s!"python executor: {if bad == 0 then "all checks ok" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.Py
