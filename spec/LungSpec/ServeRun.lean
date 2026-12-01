import LeanJson.Compat
import LungSpec.Reattach
import LungSpec.ServePlan
import LungSpec.ServeRead
import LungSpec.PoolRowsRead
import LungSpec.DispatchRunRead
import LungSpec.DispatchRunWorld
import LungSpec.WorkRun
/-! # LungSpec.ServeRun: what `lung-serve` decides, as pure functions (decision 0043, slice 5)

`Lung.ServeMain` (the `lung-serve` interpreter) reads files, calls the tick and the supervisor and writes files. Everything it DECIDED is here, as total functions of typed data, so that the interpreter only moves bytes:

* **The run record's layout** (`recordFiles`): the files a claim writes under `<home>/runs/<id>/` and their exact contents (`pid`, `start`, `project`, `claimed.json`, as `(name, text)` pairs the interpreter writes in order), and the
  paths (`runsDir`, `recordDir`, `procStatPath`, `specFileOf`). The reading side of the layout is shared with `lung-work` (`WorkMain.recordMade`/`loadMade` write and read `project`, `repo`, `work`, ... in the same directory);
  that code is NOT moved by this module (a later item moves it): this module states the files `serve` makes, and `lung-work` still owns its own.
* **The record read back** (`recordOf`, `natOfText`): the `pid` and `start` files' texts to a `Reattach.Record`. A text that is not a number is `none`, never 0.
* **The re-attach** (`actionOf`): the verdict of `Reattach.verdict` mapped to what the interpreter does: skip does nothing, leave says one line and touches nothing, reap says one line and calls `lung-work reap ID` with the host profile.
* **The order of a tick** (`tickOrder`): reap, tick, decode, record, spec, supervise, as data. (The interpreter performs them in this order; `scripts/test_serve.sh` observes it at the process boundary.)
* **The tick's other decisions**: the command line (`parseArgs`), the home directory (`homeOf`), the host's id and wall (`meOf`, `wallOfProfile`), a record already here for the claimed id (`gateRecord`), the age of a directory (`ageFrom`),
  the start time recorded for the process itself (`startText`).
* **The say lines** (`sayLine`, `claimedLine`, `leaveLine`, `reapLine`, `alreadyLine`, `endedLine`, `profileNotJson`, `claimNotJson`, `refusalLine`, `usageText`) as functions of their inputs.

Proved, each beside a non-vacuity witness: `natOfText_none_of_not_number` (text that is not a number is `none`), `recordFiles_names`, `recordFiles_project`, `recordFiles_claimed` (the claim is written verbatim), `recordOf_pid_none`,
`actionOf_skip`, `actionOf_leave_no_reap`, `actionOf_reap_calls`, `actionOf_reap_ids` (a reap names the id and the profile), `tickOrder_first`, `tickOrder_last`, `tickOrder_record_before_spec`, `tickOrder_nodup`,
`decisionAction_stop`, `decisionAction_verdict`, `decisionAction_stop_iff` (an orphan is said and stopped, then reaped), `heldOf_mem` (a lease is held exactly when a live row of this host says so), `heldOf_witness`, `heldOfLines_unread`,
`recordFiles_scope`, `scopeRecordOf_none`, `scopeRecordOf_in_command` (the recorded scope is the `--unit=` of the worker's command), `scopeOfText_reads_record`, `gate_record_exists`, `parseArgs_refuses_short`, `wallOfProfile_default`, `ageFrom_future`.

Not proved: that the layout the files hold is what `lung-work` reads back (`scripts/test_serve.sh` runs both programs against each other), and one difference from the interpreter's old `String.toNat?`: a number written with `_` separators (`1_0`) is now `none` (no pid, start or lease was ever written so). -/
namespace LungSpec.ServeRun
open LeanJson.Compat

/-! ## Numbers read from a file or an argument -/

/-- The characters of a text without its leading and trailing whitespace. -/
def trimChars (l : List Char) : List Char := ((l.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A natural number read from a text: the trimmed text must be decimal digits and nothing else (`Reattach.natOf`); anything else is `none`, never 0. (`String.toNat?` also accepts `_` separators, which no pid, start time or lease ever held: the reading is the stricter one, and one a kernel can compute.) -/
def natOfText (s : String) : Option Nat := Reattach.natOf (trimChars s.toList)

/-- The same, for a file that may be absent. -/
def natOfFile (t : Option String) : Option Nat := t.bind natOfText

theorem natOfText_none_of_not_number (s : String) (h : Reattach.natOf (trimChars s.toList) = none) : natOfText s = none := h

example : natOfText "abc" = none ∧ natOfText "" = none ∧ natOfText "-3" = none ∧ natOfText "4x" = none := by decide +kernel

/-- A number with a newline round-trips (a family of concrete numbers). -/
theorem natOfText_family : ∀ n ∈ [0, 1, 42, 99999, 4194304], natOfText (toString n ++ "\n") = some n := by decide +kernel

example : natOfText " 42\n" = some 42 := by decide +kernel

/-! ## Where things are -/

/-- This host's home: `LUNG_HOME`, else `$HOME/.lung` (an unset `HOME` is empty, as the interpreter always had it). -/
def homeOf (lungHome homeEnv : Option String) : String := lungHome.getD s!"{homeEnv.getD ""}/.lung"

example : homeOf (some "/x") (some "/h") = "/x" := rfl
example : homeOf none (some "/h") = "/h/.lung" := rfl
example : homeOf none none = "/.lung" := rfl

/-- The directory of the run records. -/
def runsDir (home : String) : String := s!"{home}/runs"

/-- One run record's directory. -/
def recordDir (home id : String) : String := s!"{runsDir home}/{id}"

/-- The stat file of a process. -/
def procStatPath (pid : Nat) : String := s!"/proc/{pid}/stat"

/-- The file a run's spec is written to. -/
def specFileOf (home id : String) : String := s!"{recordDir home id}/run-spec.json"

/-- The file a record's pid is read from. -/
def pidPath (dir : String) : String := s!"{dir}/pid"

/-- The file a record's start time is read from. -/
def startPath (dir : String) : String := s!"{dir}/start"

example : recordDir "/h" "i1" = "/h/runs/i1" := rfl
example : specFileOf "/h" "i1" = "/h/runs/i1/run-spec.json" := rfl

/-- The run record's own part of the layout: this process's pid, its start time (empty when unknown), the item's project and the claim line, each as the `(name, text)` the interpreter writes under the record's directory, in order. -/
def recordFiles (pid : Nat) (start project line : String) (scope : Option String := none) : List (String × String) :=
  [("pid", s!"{pid}\n"), ("start", s!"{start}\n"), ("project", project ++ "\n"), ("claimed.json", line)] ++ (scope.map fun u => ("scope", u ++ "\n")).toList

theorem recordFiles_names (p : Nat) (s pr l : String) : (recordFiles p s pr l).map Prod.fst = ["pid", "start", "project", "claimed.json"] := rfl

theorem recordFiles_claimed (p : Nat) (s pr l : String) (u : Option String) : (recordFiles p s pr l u).lookup "claimed.json" = some l := by
  cases u <;> rfl

theorem recordFiles_project (p : Nat) (s pr l : String) (u : Option String) : (recordFiles p s pr l u).lookup "project" = some (pr ++ "\n") := by
  cases u <;> rfl

/-- **The scope's name is recorded by the starter** (the typed file `scope`, one line): with a scope the record holds it, verbatim; without one the record is today's four files. -/
theorem recordFiles_scope (p : Nat) (s pr l u : String) : (recordFiles p s pr l (some u)).lookup "scope" = some (u ++ "\n") := rfl

example : recordFiles 7 "99" "lung" "{}" = [("pid", "7\n"), ("start", "99\n"), ("project", "lung\n"), ("claimed.json", "{}")] := rfl
example : recordFiles 7 "99" "lung" "{}" (some "lung-i-1-1.scope") = [("pid", "7\n"), ("start", "99\n"), ("project", "lung\n"), ("claimed.json", "{}"), ("scope", "lung-i-1-1.scope\n")] := rfl

/-- The scope unit a worker is started in, as the record holds it: only when the host names a slice (no slice, no scope, nothing recorded). -/
def scopeRecordOf (slice : Option String) (id : String) (msg gen : Nat) : Option String := slice.map fun _ => ServePlan.scopeUnitOf id msg gen

theorem scopeRecordOf_none (id : String) (msg gen : Nat) : scopeRecordOf none id msg gen = none := rfl

/-- **The recorded unit is the one the worker's command names**: for every slice, bound unit, id and delivery, the scope the record holds is the `--unit=` of the command (the two come from `ServePlan.scopeUnitOf`). -/
theorem scopeRecordOf_in_command (s u : String) (id : String) (msg gen : Nat) :
    ("--unit=" ++ ServePlan.scopeUnitOf id msg gen) ∈ ServePlan.workerCommand (some s) none (ServePlan.scopeUnitOf id msg gen) ∧
    ("--unit=" ++ ServePlan.scopeUnitOf id msg gen) ∈ ServePlan.workerCommand (some s) (some u) (ServePlan.scopeUnitOf id msg gen) ∧
    scopeRecordOf (some s) id msg gen = some (ServePlan.scopeUnitOf id msg gen) := by
  simp [ServePlan.workerCommand, ServePlan.scopeCommand, ServePlan.scopeCommandBound, scopeRecordOf]

/-- Is this a scope name systemd gave a worker (ends `.scope`, no leading dash, only the characters `ServePlan.unitKeep` and `:` allow): the grammar of a name read from a cgroup path, never a search of prose. -/
def validScopeName (cs : List Char) : Bool :=
  ".scope".toList.isSuffixOf cs && !cs.isEmpty && cs.head? != some '-' && cs.all (fun c => ServePlan.unitKeep c || c == ':')

/-- A recorded scope unit as read back: the text of the `scope` file, trimmed, when it is a unit name this program writes (`lung-` and the rest in the characters `ServePlan.unitKeep` and `:` allows, ending `.scope`, no leading dash); anything else is none: a file that is not a unit name is never handed to `systemctl`. -/
def scopeOfText (t : Option String) : Option String :=
  t.bind fun x =>
    let cs := trimChars x.toList
    if "lung-".toList.isPrefixOf cs ∧ ".scope".toList.isSuffixOf cs ∧ cs.all (fun c => ServePlan.unitKeep c || c == ':') then some (String.ofList cs) else none

/-- The pieces of a character list between each `sep`, in order (a path split at `/`, a text at `\n`). -/
def splitAtChar (sep : Char) : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: cs, cur => if c == sep then cur.reverse :: splitAtChar sep cs [] else splitAtChar sep cs (c :: cur)

/-- **The scope a worker runs in, read from its own cgroup** (`/proc/PID/cgroup`, cgroup v2: the line `0::/a/b/c.scope`, a grammar the kernel defines): the last component of the path, when it is a scope name AND one of the other components is the pool's slice (`scope_slice`). A worker not under the slice (a login session, no slice named) yields none, so a scope that is not the pool's is never recorded and never stopped. -/
def scopeOfCgroup (slice : String) (text : String) : Option String :=
  (splitAtChar '\n' text.toList []).findSome? fun l =>
    match l with
    | '0' :: ':' :: ':' :: path =>
      let parts := splitAtChar '/' path []
      match parts.getLast? with
      | some last => if validScopeName last && (parts.dropLast).contains slice.toList then some (String.ofList last) else none
      | none => none
    | _ => none

/-- The file the worker's cgroup is read from (the worker's own pid file names the pid). -/
def cgroupPathOf (workerPidText : Option String) : Option String := (natOfFile workerPidText).map fun p => s!"/proc/{p}/cgroup"

example : cgroupPathOf (some "42\n") = some "/proc/42/cgroup" ∧ cgroupPathOf none = none := by decide +kernel

/-- The scope of a worker as its cgroup shows it, when the host names a slice. -/
def adoptedScope (slice : Option String) (cgroupText : Option String) : Option String :=
  slice.bind fun s => cgroupText.bind (scopeOfCgroup s)

/-- A worker a pre-naming starter put in `run-p42-i7.scope` under the pool slice is read as that scope; the same worker with no slice named, under another slice, in a login session, or with a path that is no scope, is read as none. -/
theorem scopeOfCgroup_witness :
    scopeOfCgroup "lung-pool.slice" "0::/user.slice/user-1000.slice/user@1000.service/lung-pool.slice/run-p42-i7.scope\n" = some "run-p42-i7.scope" ∧
    scopeOfCgroup "lung-pool.slice" "0::/user.slice/user-1000.slice/user@1000.service/other.slice/run-p42-i7.scope\n" = none ∧
    scopeOfCgroup "lung-pool.slice" "0::/user.slice/user-1000.slice/session-3.scope\n" = none ∧
    scopeOfCgroup "lung-pool.slice" "0::/user.slice/lung-pool.slice/lung-pool-loop.service\n" = none ∧
    scopeOfCgroup "lung-pool.slice" "0::/\n" = none ∧
    adoptedScope none (some "0::/lung-pool.slice/run-p1-i2.scope\n") = none ∧
    adoptedScope (some "lung-pool.slice") (some "1:name=x:/q\n0::/lung-pool.slice/run-p1-i2.scope\n") = some "run-p1-i2.scope" := by
  decide +kernel

example : scopeOfText (some "lung-item9-9-1.scope\n") = some "lung-item9-9-1.scope" := by decide +kernel
example : scopeOfText none = none ∧ scopeOfText (some "") = none ∧ scopeOfText (some "-x.scope") = none ∧ scopeOfText (some "lung-a b.scope") = none ∧ scopeOfText (some "lung-a.service") = none := by decide +kernel

/-- **What the starter wrote is read back**: the unit a claim names is read as itself, for a family of concrete claims. -/
theorem scopeOfText_reads_record :
    ∀ id ∈ ["item9", "a.b-c_9", "x/y z", "é"], ∀ m ∈ [0, 9], ∀ g ∈ [1, 12],
      scopeOfText ((recordFiles 1 "2" "p" "l" (scopeRecordOf (some "s.slice") id m g)).lookup "scope") = some (ServePlan.scopeUnitOf id m g) := by
  decide +kernel

/-- **The scope to stop for a record**: the one the starter recorded (`scope` file) when it names one, else the one the worker's own cgroup shows under the pool's slice. A worker started by a starter that did not name its scope runs in one systemd named (`run-p<pid>-i<n>.scope`, MEASURED 2026-11-21: it kept a build lock for 2.5 hours after its record was reaped); the record has no `scope` file, so only the cgroup knows it. -/
def scopeFor (slice : Option String) (recorded cgroupText : Option String) : Option String :=
  scopeOfText recorded <|> adoptedScope slice cgroupText

/-- A recorded scope is never overridden by the cgroup's. -/
theorem scopeFor_recorded (slice : Option String) (r c : Option String) (u : String) (h : scopeOfText r = some u) : scopeFor slice r c = some u := by
  simp [scopeFor, h]

/-- With no recorded scope the cgroup's is used. -/
theorem scopeFor_adopted (slice : Option String) (r c : Option String) (h : scopeOfText r = none) : scopeFor slice r c = adoptedScope slice c := by
  simp [scopeFor, h]

theorem scopeFor_witness :
    scopeFor (some "lung-pool.slice") none (some "0::/u.slice/lung-pool.slice/run-p42-i7.scope\n") = some "run-p42-i7.scope" ∧
    scopeFor (some "lung-pool.slice") (some "lung-a-1-1.scope\n") (some "0::/u.slice/lung-pool.slice/run-p42-i7.scope\n") = some "lung-a-1-1.scope" ∧
    scopeFor (some "lung-pool.slice") (some "sshd.service\n") (some "0::/u.slice/session-3.scope\n") = none ∧
    scopeFor none none (some "0::/u.slice/lung-pool.slice/run-p42-i7.scope\n") = none := by
  decide +kernel

/-! ## The build lock's holder (decision 0069: one Lean build at a time per host, a `flock` on `$LAKE_CACHE_DIR/.build.lock`)

A lock whose holder can outlive its worker turns the safety measure into a host-wide stall (2026-11-21). The holder is KNOWN, not guessed: the kernel lists every `flock` in `/proc/locks` with its holder's pid and the lock file's inode, the holder's scope is read from its cgroup, and the tick writes `<dir>/.build.lock.holder` (`UNIT SINCE`, a plain file beside the lock) and says `build lock held by UNIT for N seconds`. A dead holder is not waited out: its scope is in the reap's stop list (`ServeReattach.stopScopes`), and stopping the scope releases the lock. No timeout of ours. -/

/-- The directory's lock file and its holder record. -/
def lockPath (cacheDir : String) : String := s!"{cacheDir}/.build.lock"
def lockHolderPath (cacheDir : String) : String := s!"{cacheDir}/.build.lock.holder"

/-- The pids that HOLD a `flock` on a file of this inode, from `/proc/locks` (`N: FLOCK ADVISORY WRITE PID MAJ:MIN:INODE 0 EOF`; a waiter's line has `->` where `FLOCK` is, so it is not a holder). The format is the kernel's grammar. -/
def lockPidsOf (inode : Nat) (text : String) : List Nat :=
  (splitAtChar '\n' text.toList []).filterMap fun l =>
    match Reattach.words l [] with
    | _ :: k :: _ :: _ :: p :: dev :: _ =>
      if k == "FLOCK".toList then
        match Reattach.natOf p, (splitAtChar ':' dev []).getLast?.bind Reattach.natOf with
        | some pid, some i => if i == inode then some pid else none
        | _, _ => none
      else none
    | _ => none

/-- The scope of the holder: the first holder whose cgroup shows a scope under the slice. -/
def lockHolderOf (slice : Option String) (cgroups : List (Option String)) : Option String :=
  cgroups.findSome? (adoptedScope slice)

/-- The holder record's text, and its reading (`UNIT SINCE`, the unit a scope name, since a number). -/
def holderText (unit : String) (since : Nat) : String := s!"{unit} {since}\n"

def parseHolder (t : String) : Option (String × Nat) :=
  match Reattach.words t.toList [] with
  | [u, n] => if validScopeName u then (Reattach.natOf n).map fun s => (String.ofList u, s) else none
  | _ => none

/-- When the holder was first seen: kept while the same unit holds, now when it is a new holder. -/
def holderSince (prev : Option (String × Nat)) (unit : String) (now : Nat) : Nat :=
  match prev with
  | some (u, s) => if u == unit then s else now
  | none => now

/-- **What the tick does with the lock**: with a holder, the record to write; with none, nothing is recorded (a stale record is removed). -/
def lockRecordOf (holder : Option String) (prev : Option (String × Nat)) (now : Nat) : Option (String × Nat) :=
  holder.map fun u => (u, holderSince prev u now)

def lockLine (unit : String) (now since : Nat) : String := s!"build lock held by {unit} for {now - since} seconds"

theorem holderSince_same (u : String) (s now : Nat) : holderSince (some (u, s)) u now = s := by simp [holderSince]

theorem holderSince_new (u v : String) (s now : Nat) (h : u ≠ v) : holderSince (some (u, s)) v now = now := by simp [holderSince, h]

theorem lockRecordOf_none (prev : Option (String × Nat)) (now : Nat) : lockRecordOf none prev now = none := rfl

/-- A real `/proc/locks`: a waiter (`->`), another file's lock, a POSIX lock, and the holder of inode 131075 (pid 900). -/
def sampleLocks : String :=
  "1: POSIX  ADVISORY  WRITE 11 08:01:5 0 EOF\n2: FLOCK  ADVISORY  WRITE 900 08:01:131075 0 EOF\n2: -> FLOCK  ADVISORY  WRITE 901 08:01:131075 0 EOF\n3: FLOCK  ADVISORY  WRITE 902 08:01:77 0 EOF\n"

theorem lockPidsOf_witness : lockPidsOf 131075 sampleLocks = [900] ∧ lockPidsOf 77 sampleLocks = [902] ∧ lockPidsOf 5 sampleLocks = [] := by
  decide +kernel

theorem lockHolder_witness :
    lockHolderOf (some "p.slice") [some "0::/x/session-1.scope\n", some "0::/x/p.slice/run-p9-i1.scope\n"] = some "run-p9-i1.scope" ∧
    lockHolderOf (some "p.slice") [none] = none ∧
    parseHolder (holderText "run-p9-i1.scope" 5) = some ("run-p9-i1.scope", 5) ∧ parseHolder "x.service 5\n" = none ∧
    lockRecordOf (some "u.scope") (some ("u.scope", 5)) 99 = some ("u.scope", 5) ∧
    lockRecordOf (some "v.scope") (some ("u.scope", 5)) 99 = some ("v.scope", 99) ∧
    lockLine "u.scope" 100 40 = "build lock held by u.scope for 60 seconds" := by
  decide +kernel

/-- The record a worker's files make: the pid and start read from their texts (each absent when its file is absent or not a number) and the directory's age. -/
def recordOf (pidText startText : Option String) (age : Nat) : Reattach.Record :=
  { pid := natOfFile pidText, start := natOfFile startText, ageSeconds := age }

theorem recordOf_pid_none (st : Option String) (age : Nat) : (recordOf none st age).pid = none := rfl

/-- What the files `recordFiles` wrote read back as: the pid and start put in (a family of concrete values). -/
theorem recordOf_reads_recordFiles :
    ∀ p ∈ [1, 4242, 99999], ∀ s ∈ [0, 7, 123456],
      recordOf ((recordFiles p (toString s) "x" "l").lookup "pid") ((recordFiles p (toString s) "x" "l").lookup "start") 3 = ⟨some p, some s, 3⟩ := by
  decide +kernel

example : recordOf (some "abc") (some "") 5 = ⟨none, none, 5⟩ := by decide +kernel

/-- A directory's age: now less its modification time, 0 when the time is ahead of the clock. -/
def ageFrom (now modified : Nat) : Nat := now - modified

theorem ageFrom_future (now modified : Nat) (h : now ≤ modified) : ageFrom now modified = 0 := by
  unfold ageFrom; omega

example : ageFrom 5 9 = 0 := ageFrom_future _ _ (by decide)
example : ageFrom 100 40 = 60 := rfl

/-- This process's own start time as the record holds it: field 22 of its stat (empty when the text is absent or not a stat line). -/
def startText (stat : Option String) : String :=
  match stat.bind Reattach.statOf with
  | some p => toString p.start
  | none => ""

example : startText none = "" := rfl
example : startText (some (Reattach.statText "x" 'S' 321)) = "321" := by decide +kernel
example : startText (some "garbage") = "" := by decide +kernel

/-! ## The re-attach -/

/-- The command a reap runs: the worker's own binary, `reap ID`, handed the host profile through the environment. -/
structure ReapCall where
  cmd : String
  args : List String
  env : List (String × String)
  deriving Repr, DecidableEq

/-- What the interpreter does with a run record. -/
inductive Action where
  /-- Nothing: another worker is making the record right now. -/
  | nothing
  /-- Say a line, touch nothing: the worker is running here. -/
  | leave (msg : String)
  /-- Say a line, then run the call: the worker is dead. -/
  | reap (msg : String) (call : ReapCall)
  /-- Say a line, stop the worker's process group (TERM, the grace, KILL), then run the call (the reap of its leftovers): the worker is an orphan. -/
  | stop (msg : String) (call : ReapCall)
  deriving Repr, DecidableEq

/-- The line said when a worker is left alone. -/
def leaveLine (id : String) (pid : Option Nat) : String := s!"re-attach: {id} is running here (pid {pid.getD 0}), left alone"

/-- The line said when a dead worker's leftovers are reaped. -/
def reapLine (id : String) : String := s!"re-attach: the worker of {id} is dead: destroying its worktree (its lease lapses on its own)"

/-- The reap of a run record: `lung-work reap ID` with `LUNG_HOST_PROFILE`. -/
def reapCall (id profilePath : String) : ReapCall := { cmd := "lung-work", args := ["reap", id], env := [("LUNG_HOST_PROFILE", profilePath)] }

/-- **The re-attach's action** for a record's verdict: skip does nothing, leave says one line, reap says one line and reaps. -/
def actionOf (id profilePath : String) (pid : Option Nat) : Reattach.Verdict → Action
  | .skip => .nothing
  | .leave => .leave (leaveLine id pid)
  | .reap => .reap (reapLine id) (reapCall id profilePath)

theorem actionOf_skip (id pp : String) (pid : Option Nat) : actionOf id pp pid .skip = .nothing := rfl

theorem actionOf_leave_no_reap (id pp : String) (pid : Option Nat) : ∃ m, actionOf id pp pid .leave = .leave m := ⟨_, rfl⟩

theorem actionOf_reap_calls (id pp : String) (pid : Option Nat) : ∃ m, actionOf id pp pid .reap = .reap m (reapCall id pp) := ⟨_, rfl⟩

/-- A reap names the id it reaps and the profile it was handed. -/
theorem actionOf_reap_ids (id pp : String) (pid : Option Nat) (v : Reattach.Verdict) (m : String) (c : ReapCall)
    (h : actionOf id pp pid v = .reap m c) : c.args = ["reap", id] ∧ c.env = [("LUNG_HOST_PROFILE", pp)] ∧ c.cmd = "lung-work" := by
  cases v <;> simp [actionOf] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

example : actionOf "d1" "/p.json" none .reap = .reap (reapLine "d1") ⟨"lung-work", ["reap", "d1"], [("LUNG_HOST_PROFILE", "/p.json")]⟩ := rfl
example : actionOf "l1" "/p.json" (some 5) .leave = .leave "re-attach: l1 is running here (pid 5), left alone" := rfl
example : actionOf "y" "/p.json" none .skip = .nothing := rfl

/-- A record read from the run's directory is judged by `Reattach.verdict` and then mapped: the whole re-attach decision of one directory. -/
def reattachAction (id profilePath : String) (pidText startText : Option String) (age : Nat) (stat : Option String) : Action :=
  let r := recordOf pidText startText age
  actionOf id profilePath r.pid (Reattach.verdict r (stat.bind Reattach.statOf))

/-- A dead worker's record (a pid with no process) is reaped. -/
example : reattachAction "d" "/p" (some "99999999\n") (some "1\n") 0 none = .reap (reapLine "d") (reapCall "d" "/p") := by decide +kernel

/-- A live worker's record (its own stat text, its own start) is left alone. -/
example : reattachAction "l" "/p" (some "4242\n") (some "12345\n") 0 (some (Reattach.statText "x" 'S' 12345)) = .leave (leaveLine "l" (some 4242)) := by decide +kernel

/-- A pid file that is not a number is a record with no pid: young, it is skipped (never read as pid 0). -/
example : reattachAction "n" "/p" (some "oops\n") none 3 none = .nothing := by decide +kernel

/-! ## The orphan: a live worker whose lease the queue does not show as this host's -/

/-- The line said when an orphan is stopped. -/
def orphanLine (id : String) : String := s!"orphan: {id} is not held by this host (outcome|other holder|stale delivery): stopping its worker"

/-- **The re-attach's action** for a decision (`Reattach.step`): the three of `actionOf`, and for `stop` one line, the stop, and the reap of the leftovers. -/
def decisionAction (id profilePath : String) (pid : Option Nat) : Reattach.Decision → Action
  | .skip => actionOf id profilePath pid .skip
  | .leave => actionOf id profilePath pid .leave
  | .reap => actionOf id profilePath pid .reap
  | .stop => .stop (orphanLine id) (reapCall id profilePath)

theorem decisionAction_stop (id pp : String) (pid : Option Nat) : decisionAction id pp pid .stop = .stop (orphanLine id) (reapCall id pp) := rfl

/-- Without a stop the action is `actionOf` of the verdict the decision came from. -/
theorem decisionAction_verdict (id pp : String) (pid : Option Nat) (r : Reattach.Record) (proc : Option Reattach.Proc) (held : Option (List Reattach.Lease)) (lease : Option Reattach.Lease)
    (h : Reattach.step held lease r proc ≠ Reattach.Decision.stop) : decisionAction id pp pid (Reattach.step held lease r proc) = actionOf id pp pid (Reattach.verdict r proc) := by
  unfold Reattach.step at h ⊢
  cases hv : Reattach.verdict r proc <;> simp_all [decisionAction]

/-- A stop is said and followed by the reap of the id and profile it was handed. -/
theorem decisionAction_stop_iff (id pp : String) (pid : Option Nat) (d : Reattach.Decision) (m : String) (c : ReapCall) :
    decisionAction id pp pid d = .stop m c ↔ d = .stop ∧ m = orphanLine id ∧ c = reapCall id pp := by
  cases d <;> simp [decisionAction, actionOf] <;> constructor <;> intro h <;> simp_all <;> exact h.symm

example : decisionAction "o1" "/p.json" (some 5) .stop = .stop "orphan: o1 is not held by this host (outcome|other holder|stale delivery): stopping its worker" ⟨"lung-work", ["reap", "o1"], [("LUNG_HOST_PROFILE", "/p.json")]⟩ := rfl
example : decisionAction "l1" "/p.json" (some 5) .leave = .leave (leaveLine "l1" (some 5)) := rfl

/-- The lease a claim names (`claimed.json`): its message number and delivery number; `none` when either is absent or not a number. -/
def leaseOfJson (j : Json) : Option Reattach.Lease :=
  match ServeRead.natOf j "msg", ServeRead.natOf j "gen" with
  | .ok m, .ok g => some (m, g)
  | _, _ => none

example : leaseOfJson (Json.mkObj [("claimed", "i9"), ("msg", 9), ("gen", 1)]) = some (9, 1) := by decide +kernel
example : leaseOfJson (Json.mkObj [("claimed", "i9"), ("msg", 9)]) = none := by decide +kernel
example : leaseOfJson (Json.mkObj [("msg", "nine"), ("gen", 1)]) = none := by decide +kernel

/-- The leases THIS host holds in a snapshot: the rows whose recorded holder of the row's delivery is this host. (A lease whose time has only just lapsed still has its holder, and its renewal is still accepted by the store until another host claims the item: it is held, so the worker is left alone, the safe side.) An item held by another host, a row with no holder, and an item with no live row (it has an outcome) hold nothing. -/
def heldOf (me : String) (snaps : List PoolRowsRead.Snap) : List Reattach.Lease :=
  (snaps.filter fun s => s.host == some me).map fun s => (s.msg, s.gen)

/-- A lease is held exactly when a live row of it says this host holds it. -/
theorem heldOf_mem (me : String) (snaps : List PoolRowsRead.Snap) (l : Reattach.Lease) :
    l ∈ heldOf me snaps ↔ ∃ s ∈ snaps, s.host = some me ∧ (s.msg, s.gen) = l := by
  simp only [heldOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨s, ⟨hs, h1⟩, h3⟩; exact ⟨s, hs, h1, h3⟩
  · rintro ⟨s, hs, h1, h3⟩; exact ⟨s, ⟨hs, h1⟩, h3⟩

/-- A snapshot row as the example needs it. -/
def sampleSnap (msg gen : Nat) (visible : Bool) (host : Option String) : PoolRowsRead.Snap :=
  { msg, gen, visible, exhausted := false, host, enq := 0, vt := 0, now := 0,
    body := { id := "x", deps := [], keys := [], cls := .impl, needs := [], retries := 1, priority := 1 } }

theorem heldOf_witness :
    heldOf "h1" [sampleSnap 9 1 false (some "h1"), sampleSnap 8 2 false (some "h2"), sampleSnap 7 1 true (some "h1"), sampleSnap 6 1 false none] = [(9, 1), (7, 1)] := by decide +kernel

/-- **The leases held, from the snapshot's rows as the store wrote them**: `none` when a row cannot be read (the snapshot is then no evidence of anything); the caller passes `none` itself when the store could not be reached. -/
def heldOfLines (me : String) (lines : List String) : Option (List Reattach.Lease) :=
  ((PoolRowsRead.readRows "snapshot" PoolRowsRead.snapOf lines).toOption).map (heldOf me)

theorem heldOfLines_empty : heldOfLines "h1" [] = some [] := by decide +kernel

/-- A snapshot with a row that cannot be read is unread: no lease is held, none is claimed to be held (`Json.parse` is a compiled parser the kernel does not unfold, so the witness that such a row exists is the process-boundary case of `scripts/test_serve.sh`). -/
theorem heldOfLines_unread (me : String) (lines : List String) (e : String) (h : PoolRowsRead.readRows "snapshot" PoolRowsRead.snapOf lines = .error e) :
    heldOfLines me lines = none := by
  simp [heldOfLines, h, Except.toOption]

/-- The file the worker's process-group leader wrote its pid to (`ServePlan`'s `pidFile`). -/
def workerPidPath (dir : String) : String := s!"{dir}/worker.pid"

example : workerPidPath "/h/runs/i1" = "/h/runs/i1/worker.pid" := rfl

/-- The file a record's claim is read from. -/
def claimedPath (dir : String) : String := s!"{dir}/claimed.json"

/-- The file the starter wrote the worker's scope unit name to (`recordFiles`). -/
def scopePath (dir : String) : String := s!"{dir}/scope"

example : scopePath "/h/runs/i1" = "/h/runs/i1/scope" := rfl

/-- The grace of the stop, and its poll, in milliseconds: the supervisor's own (`ServePlan`). -/
def stopGraceMs : Nat := ServePlan.killAfterMs
def stopPollMs : Nat := ServePlan.pollMs

/-- Is the process gone: no stat file, or a zombie (it only waits to be reaped). -/
def goneOf (stat : Option String) : Bool :=
  match stat.bind Reattach.statOf with
  | none => true
  | some p => p.state == 'Z'

example : goneOf none = true ∧ goneOf (some (Reattach.statText "x" 'Z' 1)) = true ∧ goneOf (some (Reattach.statText "x" 'S' 1)) = false := by decide +kernel

/-- The `kill` arguments of the polite stop and of the hard stop of the worker's process group: the supervisor's (`termArgs`, `killNowArgs`) over the pid file's text; `none` when the file holds no pid. -/
def stopTerm (pidText : Option String) : Option (Array String) := DispatchRunRead.termArgs (DispatchRunRead.pidOf (pidText.getD ""))
def stopKill (pidText : Option String) : Option (Array String) := DispatchRunRead.killNowArgs (DispatchRunRead.pidOf (pidText.getD ""))

theorem stopTerm_flag (t : Option String) (a : Array String) (h : stopTerm t = some a) : a[0]? = some "-TERM" := DispatchRunRead.termArgs_flag _ a h

theorem stopKill_flag (t : Option String) (a : Array String) (h : stopKill t = some a) : a[0]? = some "-KILL" := DispatchRunRead.killNowArgs_flag _ a h

/-- The pid of the worker's group, as a number (for looking at its stat). -/
def stopPid (pidText : Option String) : Option Nat := natOfFile pidText

example : stopPid (some "42\n") = some 42 := by decide +kernel
example : stopPid none = none := rfl

/-! ## The order of a tick -/

/-- The steps of one tick. -/
inductive Step where
  | reap | tick | decode | record | spec | supervise
  deriving Repr, DecidableEq

/-- **The order of a tick**: reap the dead, tick (guard, choice, claim), decode the claim, make the run record, compose the spec, supervise the run. -/
def tickOrder : List Step := [.reap, .tick, .decode, .record, .spec, .supervise]

theorem tickOrder_first : tickOrder.head? = some .reap := rfl

theorem tickOrder_last : tickOrder.getLast? = some .supervise := rfl

theorem tickOrder_nodup : tickOrder.Nodup := by decide

/-- The record is made before its spec is composed, and both before the run is supervised. -/
theorem tickOrder_record_before_spec : tickOrder.idxOf .record < tickOrder.idxOf .spec ∧ tickOrder.idxOf .spec < tickOrder.idxOf .supervise := by decide

/-! ## The other decisions of a tick -/

/-- A record already here for the claimed id: the item is not run twice (its lease lapses); otherwise the run goes on. -/
inductive Gate where
  | run
  | already
  deriving Repr, DecidableEq

def gateRecord (recordExists : Bool) : Gate := if recordExists then .already else .run

theorem gate_record_exists (b : Bool) : gateRecord b = .already ↔ b = true := by
  cases b <;> simp [gateRecord]

example : gateRecord true = .already ∧ gateRecord false = .run := ⟨rfl, rfl⟩

/-- The command line: the profile path, the queue, the lease and the beat in seconds; `none` (the usage) when it has not four words or a number is not one. -/
def parseArgs : List String → Option (String × String × Nat × Nat)
  | [profilePath, queue, lease, beat] =>
    match natOfText lease, natOfText beat with
    | some l, some b => some (profilePath, queue, l, b)
    | _, _ => none
  | _ => none

theorem parseArgs_refuses_short (a : String) : parseArgs [a] = none := rfl

example : parseArgs ["p.json", "pool", "120", "30"] = some ("p.json", "pool", 120, 30) := by decide +kernel
example : parseArgs ["p.json", "pool", "x", "30"] = none := by decide +kernel
example : parseArgs ["p.json", "pool", "120"] = none := rfl

/-- The usage line. -/
def usageText : String := "usage: lung-serve PROFILE.json QUEUE LEASE_S BEAT_S"

/-- The host's id, from its profile (`?` when it has none). -/
def meOf (prof : Json) : String := ((prof.getObjVal? "id").toOption.bind (·.getStr?.toOption)).getD "?"

example : meOf (Json.mkObj [("id", "h1")]) = "h1" := by decide +kernel
example : meOf (Json.mkObj []) = "?" := by decide +kernel

/-- The default of `orchestrate_wall_s` when the profile has none: six hours (docs/limits.md, "Worker time settings"), a timeout against a hung run holding a worktree, never a limit on what a model reads or produces. -/
def defaultWallSeconds : Nat := 21600

/-- The host profile's `scope_slice`: the cgroup slice each worker's own scope goes under (absent: the worker is not given one, as before). -/
def sliceOfProfile (prof : Json) : Option String := (prof.getObjVal? "scope_slice").toOption.bind (·.getStr?.toOption)

example : sliceOfProfile (Json.mkObj []) = none := by decide +kernel
example : sliceOfProfile (Json.mkObj [("scope_slice", "lung-pool.slice")]) = some "lung-pool.slice" := by decide +kernel

/-- The host profile's `scope_bind_unit`: the name of the loop's own unit, to which each worker's scope is bound (absent or empty: no binding, as before; no unit name is a default). -/
def bindUnitOfProfile (prof : Json) : Option String :=
  match (prof.getObjVal? "scope_bind_unit").toOption.bind (·.getStr?.toOption) with
  | some "" => none
  | r => r

example : bindUnitOfProfile (Json.mkObj []) = none := by decide +kernel
example : bindUnitOfProfile (Json.mkObj [("scope_bind_unit", "")]) = none := by decide +kernel
example : bindUnitOfProfile (Json.mkObj [("scope_bind_unit", "lung-pool-loop.service")]) = some "lung-pool-loop.service" := by decide +kernel

/-- The host profile's `orphan_scope_grace_s`: the seconds a scope of the pool slice that no run record claims may live before the sweep stops it. Absent (or not a number): none, and the sweep is off (`ScopeSweep.refusal`); there is no default number. -/
def scopeGraceOfProfile (prof : Json) : Option Nat := (prof.getObjVal? "orphan_scope_grace_s").toOption.bind (·.getNat?.toOption)

example : scopeGraceOfProfile (Json.mkObj []) = none := by decide +kernel
example : scopeGraceOfProfile (Json.mkObj [("orphan_scope_grace_s", 600)]) = some 600 := by decide +kernel

/-- The profile's `orchestrate_wall_s`, else the default. -/
def wallOfProfile (prof : Json) : Nat :=
  WorkRun.secondsOr ((prof.getObjVal? "orchestrate_wall_s").toOption.bind (·.getNat?.toOption)) defaultWallSeconds

theorem wallOfProfile_default (prof : Json) (h : (prof.getObjVal? "orchestrate_wall_s").toOption.bind (·.getNat?.toOption) = none) : wallOfProfile prof = 21600 := by
  simp [wallOfProfile, WorkRun.secondsOr, h, defaultWallSeconds]

example : wallOfProfile (Json.mkObj []) = 21600 := wallOfProfile_default _ (by decide +kernel)
example : wallOfProfile (Json.mkObj [("orchestrate_wall_s", 3600)]) = 3600 := by decide +kernel

/-! ## The say lines -/

/-- A line on stderr: the timestamp, the host, the message. -/
def sayLine (date me msg : String) : String := s!"{date} {me}: {msg}"

example : sayLine "T" "h1" "m" = "T h1: m" := rfl

/-- The claim said. -/
def claimedLine (id : String) (msg gen lease : Nat) : String := s!"claimed {id} (message {msg}, delivery {gen}, lease {lease}s)"

/-- A record is here already. -/
def alreadyLine (id : String) : String := s!"{id} has a run record here already; its lease will lapse"

/-- The run ended. -/
def endedLine (id : String) (code : UInt32) : String := s!"SUPERVISED {id}: the run ended ({code})"

/-- The profile file is not JSON. -/
def profileNotJson (path : String) : String := s!"dispatch: {path} is not JSON"

/-- The tick's claim line is not JSON. -/
def claimNotJson (line : String) : String := s!"dispatch: the claim is not JSON: {line}"

/-- A claim refused, by the field. -/
def refusalLine (r : ServeRead.Refusal) : String := s!"dispatch: {r.text}"

/-- A profile that does not decode. -/
def profileRefusedLine (why : String) : String := s!"dispatch: {why}"

/-! ## Loading the host profile -/

/-- Which profile file to read, if any: `none` when the argument is empty or `"@db"` (load from the database), otherwise `some profilePath`. -/
def profileFilePath? (profilePath : String) : Option String :=
  if profilePath.isEmpty || profilePath == "@db" then none else some profilePath

/-- Empty or `"@db"` selects database loading, never a file read. -/
theorem profileFilePath?_db (p : String) (h : p = "" ∨ p = "@db") : profileFilePath? p = none := by
  rcases h with rfl | rfl <;> simp [profileFilePath?]

/-- Any non-empty path other than `"@db"` is read from disk verbatim. -/
theorem profileFilePath?_file (p : String) (hne : p ≠ "") (hdb : p ≠ "@db") : profileFilePath? p = some p := by
  simp [profileFilePath?, String.isEmpty, hne, hdb]

example : profileFilePath? "" = none ∧ profileFilePath? "@db" = none ∧ profileFilePath? "/etc/host.json" = some "/etc/host.json" := by
  decide +kernel

/-- Format a database-loaded host profile (or its failure) for `lung-serve`. -/
def dbProfileResult : Except String Json → Except String (Json × String)
  | .ok prof => .ok (prof, prof.compress)
  | .error err => .error (profileRefusedLine err)

/-- A database profile keeps the decoded JSON alongside its compressed text. -/
theorem dbProfileResult_ok (prof : Json) : dbProfileResult (.ok prof) = .ok (prof, prof.compress) := rfl

/-- A database profile failure is formatted with `profileRefusedLine` (never silently turned into an empty profile). -/
theorem dbProfileResult_error (err : String) : dbProfileResult (.error err) = .error (profileRefusedLine err) := rfl

example : dbProfileResult (.ok (Json.mkObj [("id", "h1")])) = .ok (Json.mkObj [("id", "h1")], (Json.mkObj [("id", "h1")]).compress) := rfl
example : dbProfileResult (.error "db down") = .error "dispatch: db down" := rfl

/-- Decode a host profile read from `profilePath`; anything that is not JSON fails with `profileNotJson`. -/
def fileProfileResult (profilePath profText : String) : Except String (Json × String) :=
  match (Json.parse profText).toOption with
  | some prof => .ok (prof, profText)
  | none => .error (profileNotJson profilePath)

/-- Valid JSON text from `path` returns the parsed JSON and the original text. -/
theorem fileProfileResult_ok (path text : String) (prof : Json) (h : Json.parse text = .ok prof) :
    fileProfileResult path text = .ok (prof, text) := by
  simp [fileProfileResult, h, Except.toOption]

/-- Invalid JSON text from `path` fails with `profileNotJson path` (never `null` or `{}`). -/
theorem fileProfileResult_error (path text err : String) (h : Json.parse text = .error err) :
    fileProfileResult path text = .error (profileNotJson path) := by
  simp [fileProfileResult, h, Except.toOption]

/-- Non-vacuity (`Json.parse` is a compiled parser the kernel does not unfold): `.ok` and `.error` both occur on `Except String Json`. -/
example : (Except.ok Json.null : Except String Json).toOption = some Json.null := rfl
example : (Except.error "bad" : Except String Json).toOption = none := rfl

example : claimedLine "i9" 9 1 120 = "claimed i9 (message 9, delivery 1, lease 120s)" := rfl
example : refusalLine (.missing "project") = "dispatch: the claim has no `project`" := rfl
example : endedLine "i9" 0 = "SUPERVISED i9: the run ended (0)" := rfl
example : alreadyLine "i9" = "i9 has a run record here already; its lease will lapse" := rfl

/-- The host profile's `tmp`: where the worker's scratch lives (absent: the worker keeps its parent's `TMPDIR`). An empty string is none, as the shell's `jq -r '.tmp // empty'` and `[ -z .. ]` have it. -/
def tmpOfProfile (prof : Json) : Option String :=
  match (prof.getObjVal? "tmp").toOption.bind (·.getStr?.toOption) with
  | some "" => none
  | r => r

example : tmpOfProfile (Json.mkObj []) = none := by decide +kernel
example : tmpOfProfile (Json.mkObj [("tmp", "")]) = none := by decide +kernel
example : tmpOfProfile (Json.mkObj [("tmp", "/dev/shm/x")]) = some "/dev/shm/x" := by decide +kernel

/-- **The facts of a tick**: what the claiming process holds and what its host profile says (the wall, and the slice workers run in). -/
def factsOf (home : String) (keepRoot : Option String) (cwd : String) (lease beat now : Nat) (prof : Json) : ServePlan.Facts :=
  { home, keepRoot, cwd, lease, beatSeconds := beat, nowSeconds := now, orchestrateWallSeconds := wallOfProfile prof, slice := sliceOfProfile prof, tmp := tmpOfProfile prof, bindUnit := bindUnitOfProfile prof }

theorem factsOf_slice (home keepRoot cwd lease beat now prof) : (factsOf home keepRoot cwd lease beat now prof).slice = sliceOfProfile prof := rfl

theorem factsOf_bindUnit (home keepRoot cwd lease beat now prof) : (factsOf home keepRoot cwd lease beat now prof).bindUnit = bindUnitOfProfile prof := rfl

theorem factsOf_tmp (home keepRoot cwd lease beat now prof) : (factsOf home keepRoot cwd lease beat now prof).tmp = tmpOfProfile prof := rfl

theorem factsOf_wall (home keepRoot cwd lease beat now prof) : (factsOf home keepRoot cwd lease beat now prof).orchestrateWallSeconds = wallOfProfile prof := rfl

theorem factsOf_carries (home keepRoot cwd lease beat now prof) :
    (factsOf home keepRoot cwd lease beat now prof).home = home ∧ (factsOf home keepRoot cwd lease beat now prof).lease = lease ∧
    (factsOf home keepRoot cwd lease beat now prof).beatSeconds = beat ∧ (factsOf home keepRoot cwd lease beat now prof).nowSeconds = now := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Steward wake dispatch -/

/-- If `j`'s `"body"` is a steward wake message (`ServeRead.isStewardWakeBody`), return that body JSON; otherwise `none`. -/
def stewardWakeBody? (j : Json) : Option Json :=
  let body := (j.getObjVal? "body").toOption.getD Json.null
  if ServeRead.isStewardWakeBody body then some body else none

/-- A claim whose body is not a steward wake returns `none`. -/
theorem stewardWakeBody?_none (j : Json)
    (h : ServeRead.isStewardWakeBody ((j.getObjVal? "body").toOption.getD Json.null) = false) :
    stewardWakeBody? j = none := by
  simp [stewardWakeBody?, h]

/-- A claim whose `"body"` is a steward wake returns `some body`. -/
theorem stewardWakeBody?_some (j body : Json)
    (hb : j.getObjVal? "body" = .ok body) (hw : ServeRead.isStewardWakeBody body = true) :
    stewardWakeBody? j = some body := by
  simp [stewardWakeBody?, hb, Except.toOption, hw]

example : (stewardWakeBody? (Json.mkObj [("body", Json.mkObj [("kind", "outcome_wake"), ("project", "lung")])])).isSome = true := by decide +kernel
example : (stewardWakeBody? (Json.mkObj [("body", Json.mkObj [("project", "lung"), ("intent", "x")])])).isNone = true := by decide +kernel

/-- The wake payload file path for a message delivery. -/
def wakeFilePath (home : String) (msg gen : Nat) : String :=
  s!"{home}/wake-{msg}-{gen}.json"

example : wakeFilePath "/h" 9 1 = "/h/wake-9-1.json" := rfl

/-- Environment variables passed to `lung-steward --wake-file`: `LUNG_HOST_PROFILE` when loaded from a file, empty when loaded from the database. -/
def stewardWakeEnv (profilePath : String) : Array (String × Option String) :=
  match profileFilePath? profilePath with
  | none => #[]
  | some p => #[("LUNG_HOST_PROFILE", some p)]

/-- Database-mode profile (`""` or `"@db"`) passes no `LUNG_HOST_PROFILE` environment override. -/
theorem stewardWakeEnv_db (p : String) (h : p = "" ∨ p = "@db") : stewardWakeEnv p = #[] := by
  simp [stewardWakeEnv, profileFilePath?_db p h]

/-- File-mode profile passes `LUNG_HOST_PROFILE` verbatim. -/
theorem stewardWakeEnv_file (p : String) (hne : p ≠ "") (hdb : p ≠ "@db") :
    stewardWakeEnv p = #[("LUNG_HOST_PROFILE", some p)] := by
  simp [stewardWakeEnv, profileFilePath?_file p hne hdb]

example : stewardWakeEnv "" = #[] ∧ stewardWakeEnv "@db" = #[] ∧ stewardWakeEnv "/p.json" = #[("LUNG_HOST_PROFILE", some "/p.json")] := by
  decide +kernel

/-- Outcome JSON reported to the queue after `lung-steward --wake-file` exits: `done`/`steward` on exit code 0, `blocked`/`stewardFailed` with trimmed stderr otherwise. -/
def stewardWakeOutcome (exitCode : UInt32) (stderr : String) : String :=
  if exitCode == 0 then "{\"outcome\":\"done\",\"kind\":\"steward\"}"
  else (Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "stewardFailed"), ("what", Json.str stderr.trimAscii.toString)]).compress

/-- Exit code 0 reports a `done` steward outcome. -/
theorem stewardWakeOutcome_ok (stderr : String) :
    stewardWakeOutcome 0 stderr = "{\"outcome\":\"done\",\"kind\":\"steward\"}" := by
  simp [stewardWakeOutcome]

/-- Non-zero exit code reports a `blocked`/`stewardFailed` outcome carrying the trimmed stderr. -/
theorem stewardWakeOutcome_err (code : UInt32) (stderr : String) (h : code ≠ 0) :
    stewardWakeOutcome code stderr =
      (Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "stewardFailed"), ("what", Json.str stderr.trimAscii.toString)]).compress := by
  simp [stewardWakeOutcome, h]

example : stewardWakeOutcome 0 "ignored" = "{\"outcome\":\"done\",\"kind\":\"steward\"}" := rfl
example : stewardWakeOutcome 1 "boom" = (Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "stewardFailed"), ("what", Json.str ("boom".trimAscii.toString))]).compress := rfl

end LungSpec.ServeRun
