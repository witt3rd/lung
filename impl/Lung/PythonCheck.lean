import Lung.Python
/-! # Offline self-tests of the Python executor and its bubblewrap jail (`lung-check`)

Tests the executor (`Lung.Py.Sandbox`: state persistence, helpers, read-only workspace, skills,
protected paths, network isolation, output cap, concurrent `par`, env clearing, runaway kill)
and the jail boundaries (`.git` hole, hostile skill names, hidden login store).
Test code: not part of what `lung-agent` executes. -/
namespace Lung.PythonCheck
open Lung.Py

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


/-- Offline self-tests of `/proc` parsers and `LungSpec.ProcProgress` strike watching (`proc_progress`). -/
def procProgressSelfTest (tmp : System.FilePath) : IO Nat := do
  let mut bad := 0
  let check (name : String) (ok : Bool) : IO Nat := do
    unless ok do IO.eprintln s!"proc progress selftest FAILED: {name}"
    pure (if ok then 0 else 1)
  -- 1. Pure `/proc` parsers: well-formed inputs vs malformed/absent (`none`, never a guess)
  bad := bad + (← check "parseStatCpuTicks reads utime+stime+cutime+cstime past comm with parens"
    (parseStatCpuTicks "369 (py (test)) R 2 0 0 0 -1 4194304 1065 0 0 0 12 3 4 5 30 10" == some 24))
  bad := bad + (← check "parseStatCpuTicks returns none on malformed stat"
    (parseStatCpuTicks "bad stat line" == none && parseStatCpuTicks "" == none))
  bad := bad + (← check "parseIoWchar reads wchar and returns none when absent"
    (parseIoWchar "rchar: 100\nwchar: 4096\nsyscr: 1\n" == some 4096 && parseIoWchar "rchar: 100\n" == none))
  bad := bad + (← check "parseStatusRssKb reads VmRSS and returns none when absent"
    (parseStatusRssKb "Name:\tpython3\nVmRSS:\t   9728 kB\n" == some 9728 && parseStatusRssKb "Name:\tpython3\n" == none))
  bad := bad + (← check "parseChildrenPids splits whitespace and ignores non-numbers"
    (parseChildrenPids "411 412\n" == [411, 412] && parseChildrenPids "" == []))
  let (obs1, lb1) := obsFromSnaps
    { cpuMs := some 100, bytes := some 500, descendants := some 1, rssKb := some 8000 }
    { cpuMs := some 150, bytes := some 700, descendants := some 2, rssKb := some 9000 }
    1000 1300 1000
  bad := bad + (← check "obsFromSnaps computes deltas and updates lastByteMs when bytes advance"
    (obs1.kind == .strike && obs1.elapsedMs == 300 && obs1.cpuMsDelta == some 50 && obs1.bytesDelta == some 200
      && obs1.sinceByteMs == some 0 && obs1.descendants == some 2 && obs1.rssKb == some 9000 && lb1 == 1300))
  let (obs2, lb2) := obsFromSnaps
    { cpuMs := some 150, bytes := some 700 }
    { cpuMs := some 150, bytes := some 700 }
    1000 1600 1300
  bad := bad + (← check "obsFromSnaps keeps lastByteMs and computes sinceByteMs when bytes do not advance"
    (obs2.bytesDelta == some 0 && obs2.sinceByteMs == some 300 && lb2 == 1300))
  let (obsNone, _) := obsFromSnaps {} {} 1000 1500 1000
  bad := bad + (← check "obsFromSnaps leaves unreadable /proc counters as none"
    (obsNone.cpuMsDelta == none && obsNone.bytesDelta == none && obsNone.sinceByteMs == none
      && obsNone.descendants == none && obsNone.rssKb == none))

  -- 2. Default-off `proc_progress`: timeoutMs governs and judgeAsk is never called
  let offCalls ← IO.mkRef 0
  let sbOff ← Sandbox.new
    { store := tmp / "store-pp-off"
    , workdir := tmp / "work-pp-off"
    , timeoutMs := 200
    , procProgress := false
    , wallMs := some 400
    , judgeAsk := some fun _ _ => do offCalls.modify (· + 1); pure [(LungSpec.ProcProgress.key, .answer 900)] }
  let offOut := (← sbOff.strike "import time; time.sleep(5)").render
  sbOff.close
  bad := bad + (← check "default-off proc_progress preserves timeoutMs and never calls judge"
    (offOut.contains "killed" && (← offCalls.get) == 0))

  -- 3. Enabled `proc_progress`: real /proc observations, progressing waits past timeoutMs, single stuck/unavailable waits, two consecutive stuck kills
  let seenObs ← IO.mkRef (#[] : Array LungSpec.ProcProgress.Obs)
  let sbOn ← Sandbox.new
    { store := tmp / "store-pp-on"
    , workdir := tmp / "work-pp-on"
    , timeoutMs := 100   -- intentionally tiny: ProcProgress must govern, not timeoutMs
    , procProgress := true
    , wallMs := some 400 -- first moment at 400/4 + 1 = 101 ms
    , judgeAsk := some fun obs _ => do
        seenObs.modify (·.push obs)
        pure [(LungSpec.ProcProgress.key, .answer 900)] }
  let okChild := (← sbOn.strike "pp_x = 41\nsh('sleep 0.5; echo child-ok')").render
  let obsArr ← seenObs.get
  bad := bad + (← check "proc_progress on waits past tiny timeoutMs when judge says progressing and reads /proc"
    (okChild.contains "child-ok" && !okChild.contains "killed" && obsArr.size >= 1
      && obsArr.all fun o => o.kind == .strike && o.rssKb.isSome && o.descendants.isSome
          && o.cpuMsDelta.isSome && o.bytesDelta.isSome && o.sinceByteMs.isSome))

  -- Single stuck -> unavailable -> progressing resets consecutiveStuck; two consecutive stuck kills and namespace survives
  let seqIdx ← IO.mkRef 0
  let answers : Array LungSpec.Judge.Judgment :=
    #[.answer 50, .failed, .answer 500, .answer 900, .answer 50, .answer 50]
  let sbStuck ← Sandbox.new
    { store := tmp / "store-pp-stuck"
    , workdir := tmp / "work-pp-stuck"
    , timeoutMs := 100
    , procProgress := true
    , wallMs := some 200 -- first moment at 200/4 + 1 = 51 ms, then 102, 204, 408...
    , judgeAsk := some fun _ _ => do
        let i ← seqIdx.modifyGet fun n => (n, n + 1)
        let j := answers.getD i (.answer 50)
        pure [(LungSpec.ProcProgress.key, j)] }
  discard <| sbStuck.strike "pp_keep = 99"
  let killedOut := (← sbStuck.strike "import time; time.sleep(30)").render
  let survived := (← sbStuck.strike "pp_keep").render
  sbStuck.close
  sbOn.close
  bad := bad + (← check "two consecutive stuck verdicts kill runaway strike while single stuck and unavailable wait"
    (killedOut.contains "killed" && (← seqIdx.get) >= 6 && survived == "99"))
  IO.println s!"proc progress: {if bad == 0 then "ok (parsers, default-off timeoutMs, /proc observation, fail-toward-waiting, and two-consecutive-stuck kill)" else s!"{bad} FAILED"}"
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
  let cfg : Config := { store := tmp / "store", workdir := tmp / "work", excerptBytes := some 4096, timeoutMs := 3000 }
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
  bad := bad + (← check "output is excerpted at LUNG_EXCERPT_BYTES" ((← run "sh('seq 1 5000')").contains "truncated"))
  let sbUnset ← Sandbox.new { cfg with store := tmp / "store-unset", excerptBytes := none }
  let unsetOut := (← sbUnset.strike "sh('seq 1 5000')").render
  sbUnset.close
  bad := bad + (← check "output is not truncated when LUNG_EXCERPT_BYTES is unset" (!unsetOut.contains "truncated" && unsetOut.contains "5000"))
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
  -- Cloud microVM direct guest execution (without nested bwrap) via Lung.JailPort
  let vmSpec : LungSpec.JailPort.MicroVmSpec :=
    { vmId := "vm-test-01"
    , imageDigest := "sha256:testdigest"
    , unprivilegedUser := "worker"
    , nestedBwrap := false
    , hasPushToken := false
    , hasRootSecrets := false
    , scopedTokenRefs := ["run-token:r2"]
    , wallSeconds := 600 }
  let sbVm ← Sandbox.new { cfg with store := tmp / "store-vm", workdir := tmp / "work-vm", jail := some (.cloud vmSpec) }
  let vmVal := (← sbVm.strike "vm_x = 40
vm_x + 2").render
  sbVm.close
  let vmSurvives := (← sbVm.strike "vm_x").render
  let vmFile := (tmp / "work-vm" / "vm_out.txt").toString
  let vmWrite := (← sbVm.strike s!"write({repr vmFile}, 'microvm-ok')").render
  let vmRead := (← sbVm.strike s!"read({repr vmFile})").render
  sbVm.close
  bad := bad + (← check "cloud microVM runs code tools directly without nested bwrap"
    (vmVal == "42" && vmSurvives == "40" && vmWrite.contains "wrote" && vmRead.contains "microvm-ok"))
  let refused (label : String) (badVm : LungSpec.JailPort.MicroVmSpec) : IO Nat := do
    let sbBad ← Sandbox.new { cfg with store := tmp / "store-vm-bad", workdir := tmp / "work-vm-bad", jail := some (.cloud badVm) }
    let ok ← try
      discard <| sbBad.strike "1 + 1"
      sbBad.close
      pure false
    catch _ =>
      pure true
    check label ok
  bad := bad + (← refused "cloud microVM refuses root user" { vmSpec with unprivilegedUser := "root" })
  bad := bad + (← refused "cloud microVM refuses push token" { vmSpec with hasPushToken := true })
  bad := bad + (← refused "cloud microVM refuses root secrets" { vmSpec with hasRootSecrets := true })
  bad := bad + (← refused "cloud microVM refuses zero wallSeconds" { vmSpec with wallSeconds := 0 })
  -- Container mode (.container): runs directly without bwrap, sets HOME=/tmp and GIT_CONFIG_GLOBAL=/dev/null,
  -- persists namespace across close/respawn, and uses workdir
  let sbCtr ← Sandbox.new { cfg with store := tmp / "store-ctr", workdir := tmp / "work-ctr", jailMode := .container }
  let ctrVal := (← sbCtr.strike "ctr_x = 40
ctr_x + 2").render
  sbCtr.close
  let ctrSurvives := (← sbCtr.strike "ctr_x").render
  let ctrEnv ← sbCtr.strike "import os; print(os.environ.get('HOME', '') + '|' + os.environ.get('GIT_CONFIG_GLOBAL', '') + '|' + ('OPENROUTER_API_KEY' in os.environ).__str__() + '|' + ('DOPPLER_TOKEN' in os.environ).__str__())"
  let ctrFile := (tmp / "work-ctr" / "ctr_out.txt").toString
  let ctrWrite := (← sbCtr.strike s!"write({repr ctrFile}, 'container-ok')").render
  let ctrRead := (← sbCtr.strike s!"read({repr ctrFile})").render
  sbCtr.close
  bad := bad + (← check "container mode executes without bwrap, persists state, and sanitizes env"
    (ctrVal == "42" && ctrSurvives == "40" && ctrEnv.render.contains "/tmp|/dev/null|False|False" && ctrWrite.contains "wrote" && ctrRead.contains "container-ok"))
  let ctrArgs := LungSpec.PyStrike.containerProcessArgs
    { store := (tmp / "store-ctr").toString, workdir := (tmp / "work-ctr").toString, mode := .container }
    (some 1234) ((tmp / "store-ctr" / "guest.py").toString)
  bad := bad + (← check "containerProcessArgs launches python3 directly without bwrap and sets LUNG_EXCERPT_BYTES"
    (ctrArgs.cmd == LungSpec.Jail.guestCmd && ctrArgs.args == #[((tmp / "store-ctr" / "guest.py").toString)] &&
      ("HOME", some "/tmp") ∈ ctrArgs.env.toList && ("GIT_CONFIG_GLOBAL", some "/dev/null") ∈ ctrArgs.env.toList &&
      ("LUNG_EXCERPT_BYTES", some "1234") ∈ ctrArgs.env.toList && ("OPENROUTER_API_KEY", none) ∈ ctrArgs.env.toList))
  bad := bad + (← procProgressSelfTest tmp)
  IO.println s!"python executor: {if bad == 0 then "all checks ok" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.PythonCheck
