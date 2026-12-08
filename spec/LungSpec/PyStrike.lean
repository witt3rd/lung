import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.Outcome
import LungSpec.ProcProgress
import LungSpec.JudgeRead
import LungSpec.JudgeSteps
import LungSpec.Jail
import LungSpec.JailPort
/-! # One strike of the Python executor: what is sent, what came back and what becomes of the guest, as functions (glue D2b)

`Python.Sandbox.strike` sent a request line to a guest process inside the jail, waited for its answer up to a wall-clock limit and decided, for each way it could end,
what the model is told and whether the guest lives on: the guest could not be written to, ran too long (killed), died, exited, answered with text that is not JSON, or answered.
It also read the guest's answer (`Reply.ofJson`), worded it for the model (`Reply.render`) and read which repository a linked worktree belongs to (`gitCommonDir`). Here each is a function.
The handler spawns the guest, writes the line, waits, and performs the verdict: it keeps, forgets or kills the guest and returns the reply it was given.

* **A request carries the code as it is** (`requestJson_code`, `requestJson_op`, `requestJson_id`): the line the guest reads is the compact JSON of an object with the strike's number and the code.
* **Only a strike that ran over its limit kills the guest** (`late_kills`, `answer_keeps`, `unsent_not_ok`): the others forget a guest that is gone (`unsent_forgets`, `unread_forgets`,
  `eof_forgets`, `answer_empty`) or keep one that answered (`answer_keeps`); a guest that answered is never killed, and the namespace it pickled survives all of them (it is on disk).
* **A refused strike is a failed reply that says why** (`failed_not_ok`, `failed_silent`, `late_error`, `answer_refused`): never an `ok` reply with nothing in it; an answer that is not JSON is refused with its parse error
  and one that is JSON is read (`answer_parsed`), an empty line is the guest's exit (`answer_empty`).
* **Over the limit is a comparison of clocks** (`overdue_iff`, `overdue_start`): a strike is not late at the instant it starts, nor while it has run no longer than the limit.
* **The model is shown what the guest said** (`render_failed`, `render_none`): a failed strike shows its error, a strike with nothing to show says so.
* **A linked worktree names its repository, a plain clone and a missing `.git` name none** (`commonDir_absent`, `commonDir_plain`, `commonDir_text`).

What is **not** proved: that the guest does what it says (it is a CPython process in a jail: `docs/trust-boundary.md`); that the wait loop polls the clock (the handler's `while`);
that a killed guest is gone (`c.kill`). `impl/Lung/PyStrikeCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.PyStrike
open LeanJson.Compat LungSpec
open LungSpec.Records (mkObj_get jstr_of jbool_of)

/-! ### What the model sees -/

structure Reply where
  ok     : Bool
  value  : Json
  stdout : String
  stderr : String
  error  : Option String

/-- The guest's answer, field by field: a missing or mistyped field reads as empty (`ok` as false). -/
def Reply.ofJson (j : Json) : Reply :=
  { ok := jbool j "ok", value := (j.getObjVal? "value").toOption.getD Json.null, stdout := jstr j "stdout", stderr := jstr j "stderr",
    error := (j.getObjVal? "error").toOption.bind fun v => v.getStr?.toOption }

theorem ofJson_ok (j : Json) (b : Bool) (h : j.getObjVal? "ok" = .ok (Json.bool b)) : (Reply.ofJson j).ok = b := by
  simp [Reply.ofJson, jbool_of h]

theorem ofJson_stdout (j : Json) (s : String) (h : j.getObjVal? "stdout" = .ok (Json.str s)) : (Reply.ofJson j).stdout = s := by
  simp [Reply.ofJson, jstr_of h]

theorem ofJson_error (j : Json) (s : String) (h : j.getObjVal? "error" = .ok (Json.str s)) : (Reply.ofJson j).error = some s := by
  simp [Reply.ofJson, h, Json.getStr?, Except.toOption, pure, Except.pure]

/-- What the model sees: stdout, the value of a final expression, stderr, and any error. -/
def Reply.render (r : Reply) : String :=
  let parts : List String := [
    (if r.stdout.trimAscii.isEmpty then [] else [r.stdout.trimAscii.toString]),
    (match r.value with | .null => [] | .str v => [v] | v => [v.compress]),
    (if r.stderr.trimAscii.isEmpty then [] else [s!"[stderr]\n{r.stderr.trimAscii}"]),
    (match r.error with | some e => [s!"[error]\n{e.trimAscii}"] | none => [])].flatten
  if parts.isEmpty then "(no output)" else "\n".intercalate parts

/-- The output texts of a strike that can carry a failed command's `[exit N]` header: what it printed and the string it returned. -/
def Reply.outs (r : Reply) : List String := [r.stdout, match r.value with | .str v => v | _ => ""]

/-- **The first-write stop of a strike** (`LungSpec.Outcome.writeStopOutcome`): its uncaught exception and its failed commands' outputs, read as structure; none unless they name a refused write under the jail's read-only set. -/
def Reply.writeStop (ro : List String) (work : String) (r : Reply) : Option VbmWork.Outcome := Outcome.writeStopOutcome ro work r.error r.outs

/-- A strike that did not run: not ok, nothing said but why. -/
def failed (msg : String) : Reply := { ok := false, value := .null, stdout := "", stderr := "", error := some msg }

theorem failed_not_ok (m : String) : (failed m).ok = false := rfl

theorem failed_silent (m : String) : (failed m).stdout = "" ∧ (failed m).stderr = "" ∧ (failed m).value = Json.null := ⟨rfl, rfl, rfl⟩

/-- A strike with nothing to show says so. -/
theorem render_none (r : Reply) (h1 : r.stdout.trimAscii.isEmpty = true) (h2 : r.value = Json.null) (h3 : r.stderr.trimAscii.isEmpty = true) (h4 : r.error = none) :
    r.render = "(no output)" := by
  simp [Reply.render, h1, h2, h3, h4]

/-! ### The request -/

/-- The request the guest reads: the strike's number (as text), the operation and the code. -/
def requestJson (id : Nat) (code : String) : Json := Json.mkObj [("id", toString id), ("op", "strike"), ("code", code)]

/-- The line written to the guest: the request, compact, and a newline. -/
def request (id : Nat) (code : String) : String := (requestJson id code).compress ++ "\n"

def requestKeys : List String := ["id", "op", "code"]

theorem requestJson_code (id : Nat) (code : String) : (requestJson id code).getObjVal? "code" = .ok (Json.str code) :=
  mkObj_get _ requestKeys rfl (by decide) (by simp)

theorem requestJson_op (id : Nat) (code : String) : (requestJson id code).getObjVal? "op" = .ok (Json.str "strike") :=
  mkObj_get _ requestKeys rfl (by decide) (by simp)

theorem requestJson_id (id : Nat) (code : String) : (requestJson id code).getObjVal? "id" = .ok (Json.str (toString id)) :=
  mkObj_get _ requestKeys rfl (by decide) (by simp)

/-! ### What becomes of the guest -/

/-- What a strike comes to: the reply, and what is done to the guest. `forget`: the guest is gone (the handler stops keeping it), and why. `kill`: the guest is running and must stop, and the limit it ran over (ms).
A killed guest is also forgotten. (Options, not flags: the handler asks `if let some`, so it branches on nothing the spec decided.) -/
structure Verdict where
  reply  : Reply
  forget : Option String := none
  kill   : Option Nat := none

/-- The request could not be written: the guest was not running. -/
def unsent : Verdict := { reply := failed "the guest was not running; try again", forget := some "not running" }

/-- The strike has run longer than the limit (in ms): the guest is killed, its variables are on disk. -/
def late (timeoutMs : Nat) : Verdict :=
  { reply := failed s!"the strike ran longer than {timeoutMs / 1000}s and was killed; your variables are kept, start the work again in smaller steps", forget := some "killed", kill := some timeoutMs }

/-- Waiting for the answer failed: the guest died. -/
def unread : Verdict := { reply := failed "the guest died; try again", forget := some "died" }

/-- The guest closed its output: it exited. -/
def eof : Verdict := { reply := failed "the guest exited; try again", forget := some "exited" }

/-- What the guest wrote: an empty line is its exit; a line that is JSON is its answer; any other line is refused with the parser's words. -/
def answer (line : String) : Verdict :=
  if line.isEmpty then eof else
  match Json.parse line with
  | .ok j => { reply := Reply.ofJson j }
  | .error e => { reply := failed s!"bad guest reply: {e}" }

/-- Is the strike over its limit? The clock is the handler's; only the comparison is decided here. -/
def overdue (start now timeoutMs : Nat) : Bool := decide (timeoutMs < now - start)

theorem overdue_iff (s n t : Nat) : overdue s n t = true ↔ t < n - s := by simp [overdue]

theorem overdue_start (s t : Nat) : overdue s s t = false := by simp [overdue]

theorem unsent_forgets : unsent.forget.isSome = true ∧ unsent.kill = none := ⟨rfl, rfl⟩

theorem unsent_not_ok : unsent.reply.ok = false := rfl

theorem unread_forgets : unread.forget.isSome = true ∧ unread.kill = none := ⟨rfl, rfl⟩

theorem eof_forgets : eof.forget.isSome = true ∧ eof.kill = none := ⟨rfl, rfl⟩

theorem late_kills (t : Nat) : (late t).kill = some t ∧ (late t).forget.isSome = true := ⟨rfl, rfl⟩

theorem late_error (t : Nat) :
    (late t).reply.error = some s!"the strike ran longer than {t / 1000}s and was killed; your variables are kept, start the work again in smaller steps" := rfl

theorem answer_empty : answer "" = eof := by simp [answer]

/-- A guest that wrote a line is not forgotten and not killed, whatever the line says. -/
theorem answer_keeps (line : String) (h : line.isEmpty = false) : (answer line).forget = none ∧ (answer line).kill = none := by
  unfold answer
  simp only [h, Bool.false_eq_true, ite_false]
  split <;> exact ⟨rfl, rfl⟩

theorem answer_parsed (line : String) (j : Json) (h : line.isEmpty = false) (hp : Json.parse line = .ok j) : (answer line).reply = Reply.ofJson j := by
  simp [answer, h, hp]

theorem answer_refused (line e : String) (h : line.isEmpty = false) (hp : Json.parse line = .error e) : (answer line).reply = failed s!"bad guest reply: {e}" := by
  simp [answer, h, hp]

/-- Only a strike over its limit kills the guest. -/
theorem kill_only_late (v : Verdict) (h : v = unsent ∨ v = unread ∨ v = eof ∨ (∃ l, v = answer l)) : v.kill = none := by
  rcases h with rfl | rfl | rfl | ⟨l, rfl⟩
  · rfl
  · rfl
  · rfl
  · by_cases hl : l.isEmpty = true
    · have : l = "" := String.isEmpty_iff.mp hl
      subst this; rfl
    · exact (answer_keeps l (by simpa using hl)).2

/-! ### The repository a linked worktree belongs to -/

/-- The repository a linked worktree belongs to: its `.git` file's first line says `gitdir: <repo>/.git/worktrees/<name>`, and the repository's `.git` is two directories up.
A plain clone (`.git` a directory) and a missing `.git` belong to none, and so does a file that does not say so. -/
def commonDir (present isDir : Bool) (text : String) : Option String :=
  if !present || isDir then none else
  let line := ((text.splitOn "\n").headD "").trimAscii.toString
  if !line.startsWith "gitdir: " then none
  else ((System.FilePath.mk (line.drop 8).toString).parent.bind (·.parent)).map (·.toString)

theorem commonDir_absent (d : Bool) (t : String) : commonDir false d t = none := by simp [commonDir]

theorem commonDir_plain (t : String) : commonDir true true t = none := by simp [commonDir]

/-- A linked worktree's answer is a prefix of the directory its `.git` file names, and only a file that says `gitdir: ` names one. -/
theorem commonDir_text (t r : String) (h : commonDir true false t = some r) :
    (((t.splitOn "\n").headD "").trimAscii.toString).startsWith "gitdir: " = true := by
  unfold commonDir at h
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at h
  split at h
  · simp at h
  · rename_i hn; simpa using hn

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- Split a fenced block's content into its trimmed language tag and body. -/
def fenceLangBody (p : String) : String × String :=
  match p.splitOn "\n" with
  | [] => ("", "")
  | l :: bs => (l.trimAscii.toString, "\n".intercalate bs)

/-- Whether a trimmed fence language tag selects Python (`python` or `py`). -/
def isPythonTag (lang : String) : Bool :=
  lang == "python" || lang == "py"

/-- Walk fence-split pieces (`text.splitOn "```"`): odd-indexed pieces are fenced blocks,
returning the body of the first block tagged `python` or `py`. -/
def extractPythonAux : List String → Nat → Option String
  | [], _ => none
  | p :: rest, i =>
    if i % 2 == 1 then
      let (lang, body) := fenceLangBody p
      if isPythonTag lang then some body else extractPythonAux rest (i + 1)
    else extractPythonAux rest (i + 1)

/-- The first fenced ```` ```python ```` or ```` ```py ```` block of a reply, if any. -/
def extractPython (text : String) : Option String :=
  extractPythonAux (text.splitOn "```") 0

theorem isPythonTag_iff (lang : String) :
    isPythonTag lang = true ↔ lang = "python" ∨ lang = "py" := by
  simp [isPythonTag]

theorem isPythonTag_python : isPythonTag "python" = true := rfl

theorem isPythonTag_py : isPythonTag "py" = true := rfl

theorem isPythonTag_bash : isPythonTag "bash" = false := rfl

theorem fenceLangBody_cons (l : String) (bs : List String) (p : String)
    (h : p.splitOn "\n" = l :: bs) :
    fenceLangBody p = (l.trimAscii.toString, "\n".intercalate bs) := by
  simp [fenceLangBody, h]

theorem extractPythonAux_nil (i : Nat) : extractPythonAux [] i = none := rfl

theorem extractPythonAux_even (p : String) (rest : List String) (i : Nat) (h : i % 2 ≠ 1) :
    extractPythonAux (p :: rest) i = extractPythonAux rest (i + 1) := by
  have hb : (i % 2 == 1) = false := beq_false_of_ne h
  simp [extractPythonAux, hb]

theorem extractPythonAux_odd_match (p : String) (rest : List String) (i : Nat)
    (hi : i % 2 = 1) (ht : isPythonTag (fenceLangBody p).1 = true) :
    extractPythonAux (p :: rest) i = some (fenceLangBody p).2 := by
  have hb : (i % 2 == 1) = true := beq_iff_eq.mpr hi
  simp [extractPythonAux, hb, ht]

theorem extractPythonAux_odd_skip (p : String) (rest : List String) (i : Nat)
    (hi : i % 2 = 1) (ht : isPythonTag (fenceLangBody p).1 = false) :
    extractPythonAux (p :: rest) i = extractPythonAux rest (i + 1) := by
  have hb : (i % 2 == 1) = true := beq_iff_eq.mpr hi
  simp [extractPythonAux, hb, ht]

theorem extractPython_empty : extractPython "" = none := by
  have h : "".splitOn "```" = [""] := by
    unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [extractPython, h, extractPythonAux]

/- Non-vacuity witnesses (`String.splitOn` and `trimAscii` are well-founded so `#guard` runs the compiled parser):
   empty text, plain text, skipping non-python fence to `py`, first `python` wins over later `py`, unclosed fence, and whitespace-padded tag. -/
#guard extractPython "" == none
#guard extractPython "plain text without fences" == none
#guard extractPython "```bash\necho hi\n```\n```py\nx = 1\n```" == some "x = 1\n"
#guard extractPython "```python\na = 1\n```\n```py\nb = 2\n```" == some "a = 1\n"
#guard extractPython "```python\na = 1" == some "a = 1"
#guard extractPython "```  python  \nz = 3\n```" == some "z = 3\n"

/-! ### `/proc` process-tree parsers and snapshot delta builder (`LungSpec.ProcProgress`) -/

/-- Snapshot of a process tree's `/proc` counters; `none` for any counter that could not be read. -/
structure ProcSnap where
  cpuMs       : Option Nat := none
  bytes       : Option Nat := none
  descendants : Option Nat := none
  rssKb       : Option Nat := none
  deriving DecidableEq, Repr

/-- Total CPU ticks (`utime + stime + cutime + cstime`) from `/proc/<pid>/stat`, or `none` if malformed. -/
def parseStatCpuTicks (s : String) : Option Nat :=
  match (s.splitOn ")").reverse with
  | after :: _ :: _ =>
    let fs := (after.splitOn " ").filter (· != "")
    match fs[11]?, fs[12]?, fs[13]?, fs[14]? with
    | some u, some st, some cu, some cs =>
      match u.toNat?, st.toNat?, cu.toNat?, cs.toNat? with
      | some u, some st, some cu, some cs => some (u + st + cu + cs)
      | _, _, _, _ => none
    | _, _, _, _ => none
  | _ => none

/-- `wchar:` byte count from `/proc/<pid>/io`, or `none` if absent or malformed. -/
def parseIoWchar (s : String) : Option Nat :=
  (s.splitOn "\n").findSome? fun line =>
    let fs := (line.splitOn " ").filter (· != "")
    match fs[0]?, fs[1]? with
    | some "wchar:", some v => v.trimAscii.toString.toNat?
    | _, _ => none

/-- `VmRSS:` in KiB from `/proc/<pid>/status`, or `none` if absent or malformed. -/
def parseStatusRssKb (s : String) : Option Nat :=
  (s.splitOn "\n").findSome? fun line =>
    let fs := (line.splitOn " ").flatMap (·.splitOn "\t") |>.filter (· != "")
    match fs[0]?, fs[1]? with
    | some "VmRSS:", some v => v.trimAscii.toString.toNat?
    | _, _ => none

/-- Parse whitespace-separated child PIDs from `/proc/<pid>/task/<tid>/children`. -/
def parseChildrenPids (s : String) : List Nat :=
  ((s.splitOn " ").flatMap fun tok => tok.splitOn "\n").filterMap fun tok =>
    let t := tok.trimAscii.toString
    if t.isEmpty then none else t.toNat?

/-- Sum present `Option Nat` values, returning `none` when none are present. -/
def sumOpts (xs : List (Option Nat)) : Option Nat :=
  let vals := xs.filterMap id
  if vals.isEmpty then none else some (vals.foldl (· + ·) 0)

/-- Build a `LungSpec.ProcProgress.Obs` from two consecutive `ProcSnap`s and update `lastByteMs`. -/
def obsFromSnaps (prev cur : ProcSnap) (t0 now lastByteMs : Nat) :
    LungSpec.ProcProgress.Obs × Nat :=
  let cpuDelta := cur.cpuMs.bind fun c => prev.cpuMs.map fun p => c - p
  let bytesDelta := cur.bytes.bind fun c => prev.bytes.map fun p => c - p
  let nextLastByteMs :=
    match bytesDelta with
    | some d => if d > 0 then now else lastByteMs
    | none => lastByteMs
  let sinceByteMs :=
    match cur.bytes with
    | some _ => some (now - nextLastByteMs)
    | none => none
  let obs : LungSpec.ProcProgress.Obs :=
    { kind := .strike
    , elapsedMs := now - t0
    , cpuMsDelta := cpuDelta
    , bytesDelta := bytesDelta
    , sinceByteMs := sinceByteMs
    , descendants := cur.descendants
    , rssKb := cur.rssKb }
  (obs, nextLastByteMs)

theorem parseStatCpuTicks_empty : parseStatCpuTicks "" = none := by
  have h : "".splitOn ")" = [""] := by
    unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [parseStatCpuTicks, h]

theorem sumOpts_single (n : Nat) : sumOpts [some n] = some n := by simp [sumOpts]

theorem sumOpts_nil : sumOpts [] = none := rfl

theorem sumOpts_none_cons (xs : List (Option Nat)) : sumOpts (none :: xs) = sumOpts xs := rfl

theorem obsFromSnaps_kind (prev cur : ProcSnap) (t0 now lastByteMs : Nat) :
    (obsFromSnaps prev cur t0 now lastByteMs).1.kind = .strike := rfl

theorem obsFromSnaps_elapsed (prev cur : ProcSnap) (t0 now lastByteMs : Nat) :
    (obsFromSnaps prev cur t0 now lastByteMs).1.elapsedMs = now - t0 := rfl

theorem obsFromSnaps_empty (t0 now lastByteMs : Nat) :
    obsFromSnaps {} {} t0 now lastByteMs =
      ({ kind := .strike, elapsedMs := now - t0 }, lastByteMs) := rfl

theorem obsFromSnaps_cpuDelta_none_of_cur (prev : ProcSnap) (cur : ProcSnap) (t0 now lastByteMs : Nat)
    (h : cur.cpuMs = none) :
    (obsFromSnaps prev cur t0 now lastByteMs).1.cpuMsDelta = none := by
  simp [obsFromSnaps, h]

theorem obsFromSnaps_cpuDelta_none_of_prev (prev : ProcSnap) (cur : ProcSnap) (t0 now lastByteMs : Nat)
    (h : prev.cpuMs = none) :
    (obsFromSnaps prev cur t0 now lastByteMs).1.cpuMsDelta = none := by
  cases hc : cur.cpuMs <;> simp [obsFromSnaps, hc, h]

theorem obsFromSnaps_bytes_advance (prev cur : ProcSnap) (p c t0 now lastByteMs : Nat)
    (hp : prev.bytes = some p) (hc : cur.bytes = some c) (hadv : c - p > 0) :
    (obsFromSnaps prev cur t0 now lastByteMs).2 = now ∧
    (obsFromSnaps prev cur t0 now lastByteMs).1.bytesDelta = some (c - p) ∧
    (obsFromSnaps prev cur t0 now lastByteMs).1.sinceByteMs = some 0 := by
  simp [obsFromSnaps, hp, hc, hadv]

theorem obsFromSnaps_bytes_stall (prev cur : ProcSnap) (p c t0 now lastByteMs : Nat)
    (hp : prev.bytes = some p) (hc : cur.bytes = some c) (hst : ¬ (c - p > 0)) :
    (obsFromSnaps prev cur t0 now lastByteMs).2 = lastByteMs ∧
    (obsFromSnaps prev cur t0 now lastByteMs).1.bytesDelta = some (c - p) ∧
    (obsFromSnaps prev cur t0 now lastByteMs).1.sinceByteMs = some (now - lastByteMs) := by
  simp [obsFromSnaps, hp, hc, hst]

theorem obsFromSnaps_sinceByte_none (prev cur : ProcSnap) (t0 now lastByteMs : Nat)
    (hc : cur.bytes = none) :
    (obsFromSnaps prev cur t0 now lastByteMs).1.sinceByteMs = none ∧
    (obsFromSnaps prev cur t0 now lastByteMs).2 = lastByteMs := by
  simp [obsFromSnaps, hc]

/- Non-vacuity witnesses for `/proc` parsers and `obsFromSnaps`: -/
#guard parseStatCpuTicks "369 (py (test)) R 2 0 0 0 -1 4194304 1065 0 0 0 12 3 4 5 30 10" == some 24
#guard parseStatCpuTicks "bad stat line" == none
#guard parseIoWchar "rchar: 100\nwchar: 4096\nsyscr: 1\n" == some 4096
#guard parseIoWchar "rchar: 100\n" == none
#guard parseStatusRssKb "Name:\tpython3\nVmRSS:\t   9728 kB\n" == some 9728
#guard parseStatusRssKb "Name:\tpython3\n" == none
#guard parseChildrenPids "411 412\n" == [411, 412]
#guard sumOpts [none, some 10, none, some 5] == some 15
#guard sumOpts [none, none] == none
#guard (obsFromSnaps
  { cpuMs := some 100, bytes := some 500, descendants := some 1, rssKb := some 8000 }
  { cpuMs := some 150, bytes := some 700, descendants := some 2, rssKb := some 9000 }
  1000 1300 1000) ==
  ({ kind := .strike, elapsedMs := 300, cpuMsDelta := some 50, bytesDelta := some 200,
     sinceByteMs := some 0, descendants := some 2, rssKb := some 9000 }, 1300)
#guard (obsFromSnaps
  { cpuMs := some 150, bytes := some 700 }
  { cpuMs := some 150, bytes := some 700 }
  1000 1600 1300).2 == 1300

/-! ### Watched strike orchestration (`askProcJudge` and `Sandbox.strike` watch/timeout loops over effect ports) -/

/-- Ask the Judge port `LungSpec.ProcProgress.questions` and append the typed audit record. -/
def askProcJudgeM {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (t : Judge.Thresholds)
    (obs : ProcProgress.Obs) (hist : List ProcProgress.Sample)
    (w : ProcProgress.Watch) : m (List (String × Judge.Judgment)) := do
  let cfg ← readConfig
  let st := ProcProgress.stateOf obs hist
  let reply ← match cfg.deadline.bind fun b =>
      JudgeSteps.callOf b cfg.model cfg.key st ProcProgress.questions with
    | none => pure none
    | some (b', body) => sendJudge cfg.url cfg.key b' body
  let js := JudgeSteps.judgmentsOfReply reply ProcProgress.questions
  let entry := ProcProgress.recordOf t obs w js
  appendRecord (← readTrailPath) entry.toJson
  pure js

/-- When `cfg.deadline = none`, `askProcJudgeM` makes no HTTP call, appends the failed record, and returns failed judgments. -/
theorem askProcJudgeM_no_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (h : cfg.deadline = none)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (trail : String) (appendRecord : String → Json → m Unit)
    (t : Judge.Thresholds) (obs : ProcProgress.Obs) (hist : List ProcProgress.Sample)
    (w : ProcProgress.Watch) :
    askProcJudgeM (pure cfg) sendJudge (pure trail) appendRecord t obs hist w =
      (do
        let js := JudgeSteps.judgmentsOfReply none ProcProgress.questions
        appendRecord trail (ProcProgress.recordOf t obs w js).toJson
        pure js) := by
  simp [askProcJudgeM, h]

/-- When `sendJudge` returns `none`, `askProcJudgeM` returns `JudgeSteps.judgmentsOfReply none ProcProgress.questions`. -/
theorem askProcJudgeM_unreachable {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config)
    (trail : String) (appendRecord : String → Json → m Unit)
    (t : Judge.Thresholds) (obs : ProcProgress.Obs) (hist : List ProcProgress.Sample)
    (w : ProcProgress.Watch) :
    askProcJudgeM (pure cfg) (fun _ _ _ _ => pure none) (pure trail) appendRecord t obs hist w =
      (do
        let js := JudgeSteps.judgmentsOfReply none ProcProgress.questions
        appendRecord trail (ProcProgress.recordOf t obs w js).toJson
        pure js) := by
  cases hc : cfg.deadline.bind (fun b => JudgeSteps.callOf b cfg.model cfg.key (ProcProgress.stateOf obs hist) ProcProgress.questions) <;>
    simp [askProcJudgeM, hc]

/-- One step of watching a running strike under `ProcProgress` (returning `some elapsed` on timeout or `none` to continue). -/
def procProgressStepM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (hasFinished : m Bool)
    (readSnap : m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit)
    (t0 : Nat) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (hist : List ProcProgress.Sample)
    (prevSnap : ProcSnap) (lastByteMs : Nat) (watch : ProcProgress.Watch) :
    m (Bool × ProcSnap × Nat × ProcProgress.Watch) := do
  if ← hasFinished then
    pure (false, prevSnap, lastByteMs, watch)
  else
    let now ← monoMsNow
    let elapsed := now - t0
    if ProcProgress.due hist .strike wallMs watch.asked elapsed then
      let curSnap ← readSnap
      let (obs, nextLastByteMs) := obsFromSnaps prevSnap curSnap t0 now lastByteMs
      let js ← askJudge obs hist watch
      let ans := ProcProgress.answerOf thresholds js
      let (w', act) := ProcProgress.step watch ans
      if act == .endTimedOut then
        pure (true, curSnap, nextLastByteMs, w')
      else
        sleep10
        pure (false, curSnap, nextLastByteMs, w')
    else
      sleep10
      pure (false, prevSnap, lastByteMs, watch)

/-- `procProgressStepM` returns `timedOut = false` immediately when the task has already finished. -/
theorem procProgressStepM_finished {m : Type → Type} [Monad m] [LawfulMonad m]
    (monoMsNow : m Nat) (readSnap : m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit)
    (t0 : Nat) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (hist : List ProcProgress.Sample)
    (prevSnap : ProcSnap) (lastByteMs : Nat) (watch : ProcProgress.Watch) :
    procProgressStepM monoMsNow (pure true) readSnap askJudge sleep10 t0 wallMs thresholds hist prevSnap lastByteMs watch =
      pure (false, prevSnap, lastByteMs, watch) := by
  simp [procProgressStepM]

/-- When not due, `procProgressStepM` sleeps without reading `/proc` or asking the judge. -/
theorem procProgressStepM_not_due {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat) (readSnap : m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit)
    (t0 : Nat) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (hist : List ProcProgress.Sample)
    (prevSnap : ProcSnap) (lastByteMs : Nat) (watch : ProcProgress.Watch)
    (hd : ProcProgress.due hist .strike wallMs watch.asked (now - t0) = false) :
    procProgressStepM (pure now) (pure false) readSnap askJudge sleep10 t0 wallMs thresholds hist prevSnap lastByteMs watch =
      (do sleep10; pure (false, prevSnap, lastByteMs, watch)) := by
  simp [procProgressStepM, hd]

/-- Loop watching a running strike under `ProcProgress` until it finishes or `ProcProgress.step` returns `endTimedOut`. -/
partial def procProgressLoopM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (hasFinished : m Bool)
    (readSnap : m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit)
    (t0 : Nat) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (hist : List ProcProgress.Sample)
    (prevSnap : ProcSnap) (lastByteMs : Nat) (watch : ProcProgress.Watch) : m Bool := do
  if ← hasFinished then
    pure false
  else
    let (timedOut, nextSnap, nextLastByteMs, nextWatch) ←
      procProgressStepM monoMsNow (pure false) readSnap askJudge sleep10 t0 wallMs thresholds hist prevSnap lastByteMs watch
    if timedOut then
      pure true
    else
      procProgressLoopM monoMsNow hasFinished readSnap askJudge sleep10 t0 wallMs thresholds hist nextSnap nextLastByteMs nextWatch

/-- Fixed-wall-clock wait loop until the task finishes or `overdue t0 now timeoutMs` becomes `true`. -/
partial def overdueLoopM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (hasFinished : m Bool)
    (sleep10 : m Unit)
    (t0 timeoutMs : Nat) : m Bool := do
  if ← hasFinished then
    pure false
  else
    let now ← monoMsNow
    if overdue t0 now timeoutMs then
      pure true
    else
      sleep10
      overdueLoopM monoMsNow hasFinished sleep10 t0 timeoutMs

/-- Settle the reply line from a watched strike: append the duration sample if the verdict neither forgets nor kills, then settle. -/
def settleWatchedReplyM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (appendSample : ProcProgress.Sample → m Unit)
    (settle : Verdict → m Reply)
    (t0 : Nat) (line : String) : m Reply := do
  let v := answer line
  if v.forget.isNone && v.kill.isNone then
    let elapsed := (← monoMsNow) - t0
    appendSample ⟨.strike, elapsed⟩
  settle v

/-- An empty reply line settles with `eof` without recording a sample. -/
theorem settleWatchedReplyM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (monoMsNow : m Nat)
    (s1 s2 : ProcProgress.Sample → m Unit)
    (settle : Verdict → m Reply) (t0 : Nat) :
    settleWatchedReplyM monoMsNow s1 settle t0 "" =
      settleWatchedReplyM monoMsNow s2 settle t0 "" := by
  simp [settleWatchedReplyM, answer_empty, eof]

/-- Orchestrate one strike over effect ports (`getOrSpawn`, `nextId`, `sendLine`, `startWait`, `hasFinished`, `waitTask`, `monoMsNow`, `readProcProgressEnv`, `readSamples`, `appendSample`, `readSnap`, `askJudge`, `sleep10`, `settle`). -/
def strikeM {m : Type → Type} [Monad m] {Child Task : Type}
    (getOrSpawn : m Child)
    (childPid : Child → Nat)
    (nextId : m Nat)
    (sendLine : Child → String → m Bool)
    (startWait : Child → m Task)
    (hasFinished : Task → m Bool)
    (waitTask : Task → m (Option String))
    (monoMsNow : m Nat)
    (readProcProgressEnv : m (Option String))
    (readSamples : m (List ProcProgress.Sample))
    (appendSample : ProcProgress.Sample → m Unit)
    (readSnap : Nat → m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit)
    (settle : Verdict → m Reply)
    (procProgressCfg : Bool) (wallMs : Option Nat) (thresholds : Judge.Thresholds) (timeoutMs : Nat)
    (code : String) : m Reply := do
  let c ← getOrSpawn
  let id ← nextId
  if !(← sendLine c (request id code)) then
    return ← settle unsent
  let t ← startWait c
  let t0 ← monoMsNow
  let useProcProgress := procProgressCfg || ProcProgress.enabledOf (← readProcProgressEnv)
  if useProcProgress then
    let hist ← readSamples
    let prevSnap ← readSnap (childPid c)
    let timedOut ← procProgressLoopM monoMsNow (hasFinished t) (readSnap (childPid c)) askJudge sleep10 t0 wallMs thresholds hist prevSnap t0 {}
    if timedOut then
      let elapsed := (← monoMsNow) - t0
      return ← settle (late elapsed)
    match ← waitTask t with
    | none => settle unread
    | some line => settleWatchedReplyM monoMsNow appendSample settle t0 line
  else
    let timedOut ← overdueLoopM monoMsNow (hasFinished t) sleep10 t0 timeoutMs
    if timedOut then
      return ← settle (late timeoutMs)
    match ← waitTask t with
    | none => settle unread
    | some line => settle (answer line)

/-- If writing the request fails (`sendLine` returns `false`), `strikeM` settles immediately with `unsent`. -/
theorem strikeM_unsent {m : Type → Type} [Monad m] [LawfulMonad m] {Child Task : Type}
    (c : Child) (childPid : Child → Nat) (id : Nat)
    (startWait : Child → m Task) (hasFinished : Task → m Bool) (waitTask : Task → m (Option String))
    (monoMsNow : m Nat) (readProcProgressEnv : m (Option String)) (readSamples : m (List ProcProgress.Sample))
    (appendSample : ProcProgress.Sample → m Unit) (readSnap : Nat → m ProcSnap)
    (askJudge : ProcProgress.Obs → List ProcProgress.Sample → ProcProgress.Watch → m (List (String × Judge.Judgment)))
    (sleep10 : m Unit) (settle : Verdict → m Reply)
    (procProgressCfg : Bool) (wallMs : Option Nat) (thresholds : Judge.Thresholds) (timeoutMs : Nat)
    (code : String) :
    strikeM (pure c) childPid (pure id) (fun _ _ => pure false) startWait hasFinished waitTask
      monoMsNow readProcProgressEnv readSamples appendSample readSnap askJudge sleep10 settle
      procProgressCfg wallMs thresholds timeoutMs code = settle unsent := by
  simp [strikeM]

/-- A non-empty JSON reply line in `settleWatchedReplyM` records one `.strike` sample and settles with `answer line`. -/
theorem settleWatchedReplyM_keeps {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat)
    (appendSample : ProcProgress.Sample → m Unit)
    (settle : Verdict → m Reply) (t0 : Nat) (line : String) (hl : line.isEmpty = false) :
    settleWatchedReplyM (pure now) appendSample settle t0 line =
      (do
        appendSample ⟨.strike, now - t0⟩
        settle (answer line)) := by
  have hk := answer_keeps line hl
  simp [settleWatchedReplyM, hk.1, hk.2]

/- Non-vacuity witnesses for `askProcJudgeM`, `procProgressStepM`, `settleWatchedReplyM`, and `strikeM`: -/
example :
    Id.run (askProcJudgeM (m := Id) (pure ⟨"m", "u", "k", 10000000000⟩)
      (fun _ _ _ _ => none) (pure "/tmp/trail.jsonl") (fun _ _ => ())
      Judge.Thresholds.default { kind := .strike, elapsedMs := 100 } [] {}) =
      JudgeSteps.judgmentsOfReply none ProcProgress.questions := rfl

example :
    Id.run (procProgressStepM (m := Id) (pure 1000) (pure false) (pure {})
      (fun _ _ _ => [(ProcProgress.key, .failed)]) () 1000 none Judge.Thresholds.default [] {} 1000 {}) =
      (false, {}, 1000, {}) := rfl

example :
    (Id.run (strikeM (m := Id) (pure ()) (fun _ => 0) (pure 1) (fun _ _ => false)
      (fun _ => ()) (fun _ => true) (fun _ => none) (pure 0) (pure none) (pure [])
      (fun _ => ()) (fun _ => {}) (fun _ _ _ => []) () (fun v => v.reply)
      false none Judge.Thresholds.default 1000 "1+1")).error =
      unsent.reply.error := rfl

#guard (Id.run (strikeM (m := Id) (pure ()) (fun _ => 0) (pure 1) (fun _ _ => true)
    (fun _ => ()) (fun _ => true) (fun _ => some "{\"ok\":true,\"value\":2,\"stdout\":\"\",\"stderr\":\"\",\"error\":null}")
    (pure 0) (pure none) (pure []) (fun _ => ()) (fun _ => {}) (fun _ _ _ => []) ()
    (fun v => v.reply) false none Judge.Thresholds.default 1000 "1+1")).ok == true


/-- Read and parse child PIDs across all task `children` files of `pid` over effect ports. -/
def readProcChildrenM {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (pid : Nat) : m (List Nat) := do
  let tids ← readTasks pid
  let txts ← tids.filterMapM (readChildren pid)
  pure (txts.flatMap parseChildrenPids)

/-- One DFS step of collecting a process tree over effect ports: `none` when finished, `some (nextStack, nextSeen)` to continue. -/
def collectProcTreeStepM {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (stack seen : List Nat) : m (Option (List Nat × List Nat)) := do
  match stack with
  | [] => pure none
  | pid :: rest =>
    if seen.contains pid then
      pure (some (rest, seen))
    else
      let kids ← readProcChildrenM readTasks readChildren pid
      pure (some (kids ++ rest, pid :: seen))

/-- Collect the live process tree rooted at `rootPid` via `/proc/<pid>/task/*/children` over effect ports. -/
partial def collectProcTreeLoopM {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (stack seen : List Nat) : m (List Nat) := do
  match ← collectProcTreeStepM readTasks readChildren stack seen with
  | none => pure seen.reverse
  | some (nextStack, nextSeen) =>
    collectProcTreeLoopM readTasks readChildren nextStack nextSeen

/-- Collect the live process tree rooted at `rootPid` over effect ports (`readTasks`, `readChildren`). -/
def collectProcTreeM {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (rootPid : Nat) : m (List Nat) :=
  collectProcTreeLoopM readTasks readChildren [rootPid] []

/-- Read and parse one process's `/proc/<pid>/{stat,io,status}` counters over effect ports, reusing `rootStat` for `rootPid`. -/
def readPidCountersM {m : Type → Type} [Monad m]
    (readStat : Nat → m (Option String))
    (readIo : Nat → m (Option String))
    (readStatus : Nat → m (Option String))
    (rootPid : Nat) (rootStat : Option String) (pid : Nat) :
    m (Option Nat × Option Nat × Option Nat) := do
  let st ← if pid == rootPid then pure rootStat else readStat pid
  let ioTxt ← readIo pid
  let statusTxt ← readStatus pid
  pure (st.bind parseStatCpuTicks, ioTxt.bind parseIoWchar, statusTxt.bind parseStatusRssKb)

/-- Aggregate per-PID parsed counters `(cpuTicks, wchar, rssKb)` into a `ProcSnap`. -/
def snapOfCounters (pids : List Nat) (counters : List (Option Nat × Option Nat × Option Nat)) : ProcSnap :=
  let ticks := counters.map (·.1)
  let wchars := counters.map (·.2.1)
  let rsses := counters.map (·.2.2)
  { cpuMs := (sumOpts ticks).map (· * 10)
  , bytes := sumOpts wchars
  , descendants := some (pids.length - 1)
  , rssKb := sumOpts rsses }

/-- Read a `ProcSnap` for the process tree rooted at `rootPid` over effect ports; unreadable `/proc` fields stay `none`. -/
def readProcSnapM {m : Type → Type} [Monad m]
    (readStat : Nat → m (Option String))
    (readIo : Nat → m (Option String))
    (readStatus : Nat → m (Option String))
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (rootPid : Nat) : m ProcSnap := do
  let rootStat ← readStat rootPid
  if rootStat.isNone then
    pure {}
  else
    let pids ← collectProcTreeM readTasks readChildren rootPid
    let counters ← pids.mapM (readPidCountersM readStat readIo readStatus rootPid rootStat)
    pure (snapOfCounters pids counters)

theorem readProcChildrenM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (readChildren : Nat → String → m (Option String)) (pid : Nat) :
    readProcChildrenM (fun _ => pure []) readChildren pid = pure [] := by
  simp [readProcChildrenM]

theorem collectProcTreeStepM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (seen : List Nat) :
    collectProcTreeStepM readTasks readChildren [] seen = pure none := by
  simp [collectProcTreeStepM]

theorem collectProcTreeStepM_seen {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (pid : Nat) (rest seen : List Nat) (hs : seen.contains pid = true) :
    collectProcTreeStepM readTasks readChildren (pid :: rest) seen = pure (some (rest, seen)) := by
  have hm : pid ∈ seen := List.contains_iff_mem.mp hs
  simp [collectProcTreeStepM, hm]

theorem collectProcTreeStepM_unseen {m : Type → Type} [Monad m]
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (pid : Nat) (rest seen : List Nat) (hs : seen.contains pid = false) :
    collectProcTreeStepM readTasks readChildren (pid :: rest) seen =
      (do
        let kids ← readProcChildrenM readTasks readChildren pid
        pure (some (kids ++ rest, pid :: seen))) := by
  have hm : pid ∉ seen := by
    intro h
    have hc : seen.contains pid = true := List.contains_iff_mem.mpr h
    rw [hs] at hc
    cases hc
  simp [collectProcTreeStepM, hm]

theorem snapOfCounters_nil :
    snapOfCounters [] [] = { cpuMs := none, bytes := none, descendants := some 0, rssKb := none } := rfl

theorem snapOfCounters_descendants (pids : List Nat) (counters : List (Option Nat × Option Nat × Option Nat)) :
    (snapOfCounters pids counters).descendants = some (pids.length - 1) := rfl

theorem readPidCountersM_root {m : Type → Type} [Monad m] [LawfulMonad m]
    (readStat readIo readStatus : Nat → m (Option String))
    (rootPid : Nat) (rootStat : Option String) :
    readPidCountersM readStat readIo readStatus rootPid rootStat rootPid =
      (do
        let ioTxt ← readIo rootPid
        let statusTxt ← readStatus rootPid
        pure (rootStat.bind parseStatCpuTicks, ioTxt.bind parseIoWchar, statusTxt.bind parseStatusRssKb)) := by
  simp [readPidCountersM]

theorem readProcSnapM_missing_root {m : Type → Type} [Monad m] [LawfulMonad m]
    (readIo readStatus : Nat → m (Option String))
    (readTasks : Nat → m (List String))
    (readChildren : Nat → String → m (Option String))
    (rootPid : Nat) :
    readProcSnapM (fun _ => pure none) readIo readStatus readTasks readChildren rootPid = pure {} := by
  simp [readProcSnapM]

/- Non-vacuity witnesses for `readProcChildrenM`, `collectProcTreeStepM`, `snapOfCounters`, and `readProcSnapM`: -/
#guard Id.run (readProcChildrenM (m := Id) (fun _ => ["10", "11"]) (fun _ tid => if tid == "10" then some "20 21\n" else none) 10) == [20, 21]
#guard Id.run (collectProcTreeStepM (m := Id) (fun _ => ["10"]) (fun _ _ => some "20\n") [10] []) == some ([20], [10])
#guard Id.run (collectProcTreeStepM (m := Id) (fun _ => ["10"]) (fun _ _ => some "20\n") [10, 20] [10]) == some ([20], [10])
#guard snapOfCounters [10, 20] [(some 3, some 100, some 500), (some 2, none, some 300)] ==
  { cpuMs := some 50, bytes := some 100, descendants := some 1, rssKb := some 800 }
#guard Id.run (readProcSnapM (m := Id) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => []) (fun _ _ => none) 10) == {}
#guard Id.run (readProcSnapM (m := Id)
  (fun pid => if pid == 10 then some "10 (py) R 1 0 0 0 -1 0 0 0 0 0 2 3 0 0 20 0" else some "20 (sh) R 10 0 0 0 -1 0 0 0 0 0 1 1 0 0 20 0")
  (fun pid => if pid == 10 then some "wchar: 400\n" else some "wchar: 100\n")
  (fun pid => if pid == 10 then some "VmRSS:\t 512 kB\n" else some "VmRSS:\t 256 kB\n")
  (fun pid => if pid == 10 then ["10"] else [])
  (fun pid _ => if pid == 10 then some "20\n" else none)
  10) == { cpuMs := some 70, bytes := some 500, descendants := some 1, rssKb := some 768 }

/-! ### Jail policy, spawn, close, and verdict-settlement orchestration (`Lung.Py`) -/

/-- Environment entry for the window-derived excerpt budget (`LUNG_EXCERPT_BYTES`), if set. -/
def excerptEnv (excerptBytes : Option Nat) : List (String × Option String) :=
  match excerptBytes with
  | some n => [("LUNG_EXCERPT_BYTES", some (toString n))]
  | none => []

/-- `bwrap --setenv` arguments for the window-derived excerpt budget (`LUNG_EXCERPT_BYTES`), if set. -/
def excerptArgs (excerptBytes : Option Nat) : List String :=
  match excerptBytes with
  | some n => ["--setenv", "LUNG_EXCERPT_BYTES", toString n]
  | none => []

/-- Full `bwrap` argv for spawning the Python guest script under `pol`, `home`, optional `excerptBytes`, and `script`. -/
def bwrapSpawnArgs (pol : LungSpec.Jail.Policy) (home : String) (excerptBytes : Option Nat) (script : String) : List String :=
  LungSpec.Jail.argv pol home ++ excerptArgs excerptBytes ++ ["--", LungSpec.Jail.guestCmd, script]

/-- Host secret and credential keys explicitly cleared (`none`) when spawning the Python guest in `.container` mode without `bwrap`. -/
def containerClearedEnvKeys : List String :=
  [ "OPENROUTER_API_KEY"
  , "LUNG_API_KEY"
  , "DOPPLER_TOKEN"
  , "GITHUB_TOKEN"
  , "GH_TOKEN"
  , "LUNG_PUSH_TOKEN"
  , "LUNG_ADMIN_TOKEN"
  , "LUNG_SUPABASE_SERVICE_ROLE_KEY"
  , "LUNG_CREDENTIAL_FILE"
  , "LUNG_OAUTH_DIR"
  , "LUNG_BROKER_TOKEN"
  , "LUNG_LAND_TOKEN"
  , "LUNG_R2_ACCESS_KEY_ID"
  , "LUNG_R2_SECRET_ACCESS_KEY"
  , "LUNG_R2_SESSION_TOKEN"
  , "LUNG_CLICKHOUSE_PASSWORD" ]

/-- Environment overrides for spawning the Python guest directly inside an ephemeral cloud microVM. -/
def directGuestEnv (pol : LungSpec.Jail.Policy) (excerptBytes : Option Nat) : List (String × Option String) :=
  LungSpec.JailPort.guestEnvList pol.store pol.agentsSeen pol.pathExtra (LungSpec.Jail.pathValue pol) ++ excerptEnv excerptBytes

/-- Sanitized environment overrides for spawning the Python guest in `.container` mode without `bwrap`:
carries `LungSpec.Jail.containerEnv pol` (`HOME=/tmp`, `GIT_CONFIG_GLOBAL=/dev/null`, etc.),
clears inherited host secret keys via `none`, and appends `excerptEnv excerptBytes`. -/
def containerGuestEnv (pol : LungSpec.Jail.Policy) (excerptBytes : Option Nat) : List (String × Option String) :=
  (LungSpec.Jail.containerEnv pol).map (fun (k, v) => (k, some v)) ++
    containerClearedEnvKeys.map (fun k => (k, none)) ++
    excerptEnv excerptBytes

theorem excerptEnv_none : excerptEnv none = [] := rfl

theorem excerptEnv_some (n : Nat) : excerptEnv (some n) = [("LUNG_EXCERPT_BYTES", some (toString n))] := rfl

theorem excerptArgs_none : excerptArgs none = [] := rfl

theorem excerptArgs_some (n : Nat) : excerptArgs (some n) = ["--setenv", "LUNG_EXCERPT_BYTES", toString n] := rfl

theorem bwrapSpawnArgs_none (pol : LungSpec.Jail.Policy) (home script : String) :
    bwrapSpawnArgs pol home none script = LungSpec.Jail.invocation pol home script := by
  simp [bwrapSpawnArgs, excerptArgs, LungSpec.Jail.invocation]

/-- Resolve the repository common `.git` directory of a linked worktree over effect ports (`pathExists`, `isDir`, `readFile`).
Returns `none` when `.git` is absent, is a directory (plain clone), or does not start with `gitdir: `. -/
def gitCommonDirM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (isDir : String → m Bool)
    (readFile : String → m String)
    (dotGitPath : String) : m (Option String) := do
  let present ← pathExists dotGitPath
  let dir ← if present then isDir dotGitPath else pure false
  let text ← if present && !dir then readFile dotGitPath else pure ""
  pure (commonDir present dir text)

theorem gitCommonDirM_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    (isDir : String → m Bool) (readFile : String → m String) (dotGitPath : String) :
    gitCommonDirM (fun _ => pure false) isDir readFile dotGitPath = pure none := by
  simp [gitCommonDirM, commonDir_absent]

theorem gitCommonDirM_plain {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : String → m String) (dotGitPath : String) :
    gitCommonDirM (fun _ => pure true) (fun _ => pure true) readFile dotGitPath = pure none := by
  simp [gitCommonDirM, commonDir_plain]

theorem gitCommonDirM_file {m : Type → Type} [Monad m] [LawfulMonad m]
    (dotGitPath text : String) :
    gitCommonDirM (m := m) (fun _ => pure true) (fun _ => pure false) (fun _ => pure text) dotGitPath =
      pure (commonDir true false text) := by
  simp [gitCommonDirM]

/-- Build the spawn `Jail.Policy` by attaching any linked-worktree repository (`resolveGitCommonDir`) and filtering `protect` to paths that exist. -/
def jailPolicyM {m : Type → Type} [Monad m]
    (resolveGitCommonDir : String → m (Option String))
    (pathExists : String → m Bool)
    (base : LungSpec.Jail.Policy) : m LungSpec.Jail.Policy := do
  let common ← resolveGitCommonDir base.workdir
  let p := LungSpec.Jail.withGit base common
  let existing ← p.protect.filterM pathExists
  pure { p with protect := existing }

private theorem filterAuxM_pure_true {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (xs acc : List α) :
    List.filterAuxM (m := m) (fun _ => pure true) xs acc = pure (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons x xs ih => simp [List.filterAuxM, ih]

private theorem filterAuxM_pure_false {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (xs acc : List α) :
    List.filterAuxM (m := m) (fun _ => pure false) xs acc = pure acc := by
  induction xs generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons x xs ih => simp [List.filterAuxM, ih]

private theorem filterM_pure_true {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (xs : List α) : List.filterM (m := m) (fun _ => pure true) xs = pure xs := by
  simp [List.filterM, filterAuxM_pure_true]

private theorem filterM_pure_false {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (xs : List α) : List.filterM (m := m) (fun _ => pure false) xs = pure [] := by
  simp [List.filterM, filterAuxM_pure_false]

theorem jailPolicyM_all_exist {m : Type → Type} [Monad m] [LawfulMonad m]
    (common : Option String) (base : LungSpec.Jail.Policy) :
    jailPolicyM (m := m) (fun _ => pure common) (fun _ => pure true) base =
      pure (LungSpec.Jail.withGit base common) := by
  simp [jailPolicyM, filterM_pure_true]

theorem jailPolicyM_none_exist {m : Type → Type} [Monad m] [LawfulMonad m]
    (common : Option String) (base : LungSpec.Jail.Policy) :
    jailPolicyM (m := m) (fun _ => pure common) (fun _ => pure false) base =
      pure { LungSpec.Jail.withGit base common with protect := [] } := by
  simp [jailPolicyM, filterM_pure_false]

/-- Spawn (or restart) the Python guest over effect ports: when `pol.usesBwrap = false` (`.container` mode),
launches directly via `spawnDirect` + `containerGuestEnv` without invoking `bwrap`; otherwise chooses direct
cloud microVM execution or host `bwrap` via `prepareGuestSpawn`. -/
def spawnM {m : Type → Type} [Monad m] {Child : Type}
    (writeGuestScript : String → m Unit)
    (cloudConfigFromEnv : m (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → m Bool)
    (getHome : m String)
    (resolveJailPolicy : LungSpec.Jail.Policy → m LungSpec.Jail.Policy)
    (spawnDirect : String → List String → String → List (String × Option String) → m Child)
    (spawnBwrap : List String → m Child)
    (setChild : Child → m Unit)
    (pol : LungSpec.Jail.Policy)
    (jailCfg : Option LungSpec.JailPort.JailConfig)
    (excerptBytes : Option Nat)
    (script : String) : m Child := do
  writeGuestScript script
  let c ← if !pol.usesBwrap then
    spawnDirect LungSpec.Jail.guestCmd [script] pol.workdir (containerGuestEnv pol excerptBytes)
  else
    let cfgOpt ← match jailCfg with
      | some j => pure (some j)
      | none => cloudConfigFromEnv
    let direct ← match cfgOpt with
      | some j => prepareGuestSpawn j LungSpec.Jail.guestCmd [script] pol.workdir
      | none => pure false
    if direct then
      spawnDirect LungSpec.Jail.guestCmd [script] pol.workdir (directGuestEnv pol excerptBytes)
    else
      let home ← getHome
      let jailPol ← resolveJailPolicy pol
      spawnBwrap (bwrapSpawnArgs jailPol home excerptBytes script)
  setChild c
  pure c

theorem spawnM_container {m : Type → Type} [Monad m] [LawfulMonad m] {Child : Type}
    (writeGuestScript : String → m Unit)
    (cloudConfigFromEnv : m (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → m Bool)
    (getHome : m String)
    (resolveJailPolicy : LungSpec.Jail.Policy → m LungSpec.Jail.Policy)
    (spawnDirect : String → List String → String → List (String × Option String) → m Child)
    (spawnBwrap : List String → m Child)
    (setChild : Child → m Unit)
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = false)
    (jailCfg : Option LungSpec.JailPort.JailConfig) (excerptBytes : Option Nat) (script : String) :
    spawnM writeGuestScript cloudConfigFromEnv prepareGuestSpawn getHome resolveJailPolicy
      spawnDirect spawnBwrap setChild pol jailCfg excerptBytes script =
      (do
        writeGuestScript script
        let c ← spawnDirect LungSpec.Jail.guestCmd [script] pol.workdir (containerGuestEnv pol excerptBytes)
        setChild c
        pure c) := by
  simp [spawnM, hm]

theorem spawnM_no_jail {m : Type → Type} [Monad m] [LawfulMonad m] {Child : Type}
    (writeGuestScript : String → m Unit)
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → m Bool)
    (home : String) (jailPol : LungSpec.Jail.Policy)
    (spawnDirect : String → List String → String → List (String × Option String) → m Child)
    (spawnBwrap : List String → m Child)
    (setChild : Child → m Unit)
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = true) (excerptBytes : Option Nat) (script : String) :
    spawnM writeGuestScript (pure none) prepareGuestSpawn (pure home) (fun _ => pure jailPol)
      spawnDirect spawnBwrap setChild pol none excerptBytes script =
      (do
        writeGuestScript script
        let c ← spawnBwrap (bwrapSpawnArgs jailPol home excerptBytes script)
        setChild c
        pure c) := by
  simp [spawnM, hm]

theorem spawnM_direct {m : Type → Type} [Monad m] [LawfulMonad m] {Child : Type}
    (writeGuestScript : String → m Unit)
    (cloudConfigFromEnv : m (Option LungSpec.JailPort.JailConfig))
    (j : LungSpec.JailPort.JailConfig)
    (getHome : m String)
    (resolveJailPolicy : LungSpec.Jail.Policy → m LungSpec.Jail.Policy)
    (spawnDirect : String → List String → String → List (String × Option String) → m Child)
    (spawnBwrap : List String → m Child)
    (setChild : Child → m Unit)
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = true) (excerptBytes : Option Nat) (script : String) :
    spawnM writeGuestScript cloudConfigFromEnv (fun _ _ _ _ => pure true) getHome resolveJailPolicy
      spawnDirect spawnBwrap setChild pol (some j) excerptBytes script =
      (do
        writeGuestScript script
        let c ← spawnDirect LungSpec.Jail.guestCmd [script] pol.workdir (directGuestEnv pol excerptBytes)
        setChild c
        pure c) := by
  simp [spawnM, hm]

/-- Close the current guest process if one is running: kill, wait, and clear the child handle. -/
def closeM {m : Type → Type} [Monad m] {Child : Type}
    (getChild : m (Option Child))
    (killAndWait : Child → m Unit)
    (clearChild : m Unit) : m Unit := do
  if let some c := ← getChild then
    killAndWait c
    clearChild

theorem closeM_none {m : Type → Type} [Monad m] [LawfulMonad m] {Child : Type}
    (killAndWait : Child → m Unit) (clearChild : m Unit) :
    closeM (pure (none : Option Child)) killAndWait clearChild = pure () := by
  simp [closeM]

theorem closeM_some {m : Type → Type} [Monad m] [LawfulMonad m] {Child : Type}
    (c : Child) (killAndWait : Child → m Unit) (clearChild : m Unit) :
    closeM (pure (some c)) killAndWait clearChild = (do killAndWait c; clearChild) := by
  simp [closeM]

/-- Apply a `Verdict` to the guest (kill/close if `v.kill` is set, else forget if `v.forget` is set) and return `v.reply`. -/
def settleM {m : Type → Type} [Monad m]
    (close : m Unit)
    (clearChild : m Unit)
    (v : Verdict) : m Reply := do
  if let some _ := v.kill then close
  else if let some _ := v.forget then clearChild
  pure v.reply

theorem settleM_late {m : Type → Type} [Monad m] [LawfulMonad m]
    (close clearChild : m Unit) (t : Nat) :
    settleM close clearChild (late t) = (do close; pure (late t).reply) := by
  simp [settleM, late]

theorem settleM_unsent {m : Type → Type} [Monad m] [LawfulMonad m]
    (close clearChild : m Unit) :
    settleM close clearChild unsent = (do clearChild; pure unsent.reply) := by
  simp [settleM, unsent]

theorem settleM_answer_keeps {m : Type → Type} [Monad m] [LawfulMonad m]
    (close clearChild : m Unit) (line : String) (hl : line.isEmpty = false) :
    settleM close clearChild (answer line) = pure (answer line).reply := by
  have hk := answer_keeps line hl
  simp [settleM, hk.1, hk.2]

/- Non-vacuity witnesses for `excerptEnv`, `excerptArgs`, `gitCommonDirM`, `jailPolicyM`, `spawnM`, `closeM`, and `settleM`: -/
#guard excerptEnv none == []
#guard excerptEnv (some 4096) == [("LUNG_EXCERPT_BYTES", some "4096")]
#guard excerptArgs none == []
#guard excerptArgs (some 4096) == ["--setenv", "LUNG_EXCERPT_BYTES", "4096"]
#guard Id.run (gitCommonDirM (m := Id) (fun _ => false) (fun _ => true) (fun _ => "gitdir: /repo/.git/worktrees/w") "/w/.git") == none
#guard Id.run (gitCommonDirM (m := Id) (fun _ => true) (fun _ => false) (fun _ => "gitdir: /repo/.git/worktrees/w") "/w/.git") == some "/repo/.git"
#guard (Id.run (jailPolicyM (m := Id) (fun _ => some "/repo") (fun p => p == "/w/.git")
  { store := "/s", workdir := "/w", protect := ["/missing"] })).protect == ["/w/.git"]
#guard Id.run (spawnM (m := Id) (fun _ => ()) none (fun _ _ _ _ => false) "/home/u" (fun p => p)
  (fun _ _ _ _ => "direct") (fun args => if args.contains "--setenv" then "bwrap-env" else "bwrap")
  (fun _ => ()) { store := "/s", workdir := "/w" } none (some 2048) "/s/guest.py") == "bwrap-env"
#guard Id.run (spawnM (m := Id) (fun _ => ()) none (fun _ _ _ _ => false) "/home/u" (fun p => p)
  (fun cmd args _ env =>
    if cmd == LungSpec.Jail.guestCmd && args == ["/s/guest.py"] &&
       ("HOME", some "/tmp") ∈ env && ("OPENROUTER_API_KEY", none) ∈ env && ("DOPPLER_TOKEN", none) ∈ env
    then "container-ok" else "container-bad")
  (fun _ => "bwrap-unexpected")
  (fun _ => ()) { store := "/s", workdir := "/w", mode := .container } none (some 2048) "/s/guest.py") == "container-ok"
#guard Id.run (closeM (m := Id) (pure (none : Option Nat)) (fun _ => ()) ()) == ()
#guard (Id.run (settleM (m := Id) () () (late 5000))).ok == false


/-! ### Hook-bundle wiring (`PyHooks`, `mkPyHooks`, `*H`) -/

/-- Standard stdio configuration for the Python guest process. -/
abbrev pyStdio : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .null }

/-- `IO.Process.SpawnArgs` for spawning `bwrap` with the Python guest. -/
def bwrapProcessArgs (pol : LungSpec.Jail.Policy) (home : String) (excerptBytes : Option Nat) (script : String) :
    IO.Process.SpawnArgs :=
  { toStdioConfig := pyStdio, cmd := "bwrap", args := (bwrapSpawnArgs pol home excerptBytes script).toArray }

/-- `IO.Process.SpawnArgs` for spawning the Python guest directly inside an ephemeral cloud microVM. -/
def directProcessArgs (pol : LungSpec.Jail.Policy) (excerptBytes : Option Nat) (script : String) :
    IO.Process.SpawnArgs :=
  { toStdioConfig := pyStdio, cmd := LungSpec.Jail.guestCmd, args := #[script],
    cwd := some (System.FilePath.mk pol.workdir), env := (directGuestEnv pol excerptBytes).toArray }

/-- `IO.Process.SpawnArgs` for spawning the Python guest in `.container` mode without `bwrap`. -/
def containerProcessArgs (pol : LungSpec.Jail.Policy) (excerptBytes : Option Nat) (script : String) :
    IO.Process.SpawnArgs :=
  { toStdioConfig := pyStdio, cmd := LungSpec.Jail.guestCmd, args := #[script],
    cwd := some (System.FilePath.mk pol.workdir), env := (containerGuestEnv pol excerptBytes).toArray }

/-- Configuration for the Python sandbox (`Lung.Py.Config`). -/
structure Config (m : Type → Type) where
  store           : System.FilePath
  workdir         : System.FilePath
  skills          : Array (String × System.FilePath) := #[]
  agentsSeen      : String := ""
  workReadOnly    : Bool := false
  protect         : Array System.FilePath := #[]
  roExtra         : Array System.FilePath := #[]
  pathExtra       : String := ""
  network         : Bool := false
  oauthDir        : String := ""
  excerptBytes    : Option Nat := none
  timeoutMs       : Nat := 120000
  jail            : Option LungSpec.JailPort.JailConfig := none
  jailMode        : LungSpec.Jail.JailMode := .bwrap
  procProgress    : Bool := false
  wallMs          : Option Nat := none
  judgeThresholds : Judge.Thresholds := Judge.Thresholds.default
  judgeAsk        : Option (ProcProgress.Obs → List ProcProgress.Sample → m (List (String × Judge.Judgment))) := none

/-- The jail policy a config states (paths as strings): plumbing only. -/
def Config.policy {m : Type → Type} (cfg : Config m) : LungSpec.Jail.Policy :=
  { store := cfg.store.toString, workdir := cfg.workdir.toString, skills := (cfg.skills.map fun (m, d) => (m, d.toString)).toList,
    agentsSeen := cfg.agentsSeen, workReadOnly := cfg.workReadOnly, protect := (cfg.protect.map (·.toString)).toList,
    roExtra := (cfg.roExtra.map (·.toString)).toList, pathExtra := cfg.pathExtra, network := cfg.network, oauthDir := cfg.oauthDir,
    mode := cfg.jailMode }

/-- The argv of the jail (`LungSpec.Jail.argv`). -/
def bwrapArgs {m : Type → Type} (cfg : Config m) (home : String) : Array String :=
  (LungSpec.Jail.argv cfg.policy home).toArray

/-- Live sandbox state (`Lung.Py.Sandbox`), parameterized over effect monad `m`, child handle `Child`, and ref `R`. -/
structure Sandbox (m : Type → Type) (Child : IO.Process.StdioConfig → Type) (R : Type → Type) where
  cfg     : Config m
  child   : R (Option (Child pyStdio))
  n       : R Nat
  samples : R (List ProcProgress.Sample)

/-- Effect-port bundle for `Lung.Py` (`gitCommonDir`, `jailPolicy`, `spawn`, `close`, `settle`,
`readProcSnap`, `askProcJudge`, `Sandbox.new`, and `strike`), keeping all monadic adapter lambdas in `LungSpec`. -/
structure PyHooks (m : Type → Type) (Child : IO.Process.StdioConfig → Type) (Handle : Type)
    (R : Type → Type) (Tsk : Type) where
  pathExists        : String → m Bool
  isDir             : String → m Bool
  readFile          : String → m String
  readOpt           : String → m (Option String)
  readDirNamesOpt   : String → m (List String)
  writeFile         : String → String → m Unit
  createDirAll      : String → m Unit
  getEnv            : String → m (Option String)
  cloudConfigFromEnv : m (Option LungSpec.JailPort.JailConfig)
  prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → m Bool
  spawn             : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig)
  killAndWait       : Child pyStdio → m Unit
  childPid          : Child pyStdio → Nat
  sendLine          : Child pyStdio → String → m Bool
  startWait         : Child pyStdio → m Tsk
  hasFinished       : Tsk → m Bool
  waitTask          : Tsk → m (Option String)
  mkRef             : ∀ {α : Type}, α → m (R α)
  refGet            : ∀ {α : Type}, R α → m α
  refSet            : ∀ {α : Type}, R α → α → m Unit
  refModify         : ∀ {α : Type}, R α → (α → α) → m Unit
  refModifyGet      : ∀ {α β : Type}, R α → (α → β × α) → m β
  monoMsNow         : m Nat
  sleep10           : m Unit
  judgeConfig       : m JudgeRead.Config
  judgeSend         : String → String → UInt32 → Option String → m (Option Json)
  judgeTrailPath    : m String
  judgeAppendRecord : String → Json → m Unit

/-- Assemble a `PyHooks` bundle from raw `IO`/`BaseIO`-style primitives without wrapper lambdas in `impl/`. -/
def mkPyHooks {m base : Type → Type} {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk ε εT : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (pathExists : System.FilePath → base Bool)
    (isDir : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (writeFile : System.FilePath → String → m Unit)
    (createDirAll : System.FilePath → m Unit)
    (getEnv : String → base (Option String))
    (cloudConfigFromEnv : m (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → m Bool)
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (killChild : Child pyStdio → m Unit)
    (waitChild : Child pyStdio → m UInt32)
    (childPid : Child pyStdio → UInt32)
    (childStdin : Child pyStdio → Handle)
    (childStdout : Child pyStdio → Handle)
    (putStr : Handle → String → m Unit)
    (flush : Handle → m Unit)
    (getLine : Handle → m String)
    (asTask : m String → Task.Priority → base Tsk)
    (hasFinished : Tsk → base Bool)
    (rawWait : Tsk → base (Except εT String))
    (mkRef : ∀ {α : Type}, α → base (R α))
    (refGet : ∀ {α : Type}, R α → m α)
    (refSet : ∀ {α : Type}, R α → α → m Unit)
    (refModify : ∀ {α : Type}, R α → (α → α) → m Unit)
    (refModifyGet : ∀ {α β : Type}, R α → (α → β × α) → m β)
    (monoMsNow : base Nat)
    (sleep : UInt32 → base Unit)
    (judgeConfig : m JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → m (Option Json))
    (judgeTrailPath : m String)
    (judgeAppendRecord : String → Json → m Unit) :
    PyHooks m Child Handle R Tsk where
  pathExists := fun p => liftM (pathExists ⟨p⟩)
  isDir := fun p => liftM (isDir ⟨p⟩)
  readFile := fun p => readFile ⟨p⟩
  readOpt := fun p => try pure (some (← readFile ⟨p⟩)) catch _ => pure none
  readDirNamesOpt := fun p => try pure ((← readDir ⟨p⟩).toList.map (·.fileName)) catch _ => pure []
  writeFile := fun p s => writeFile ⟨p⟩ s
  createDirAll := fun p => createDirAll ⟨p⟩
  getEnv := fun k => liftM (getEnv k)
  cloudConfigFromEnv := cloudConfigFromEnv
  prepareGuestSpawn := prepareGuestSpawn
  spawn := spawn
  killAndWait := fun c => do
    try killChild c catch _ => pure ()
    try discard (waitChild c) catch _ => pure ()
  childPid := fun c => (childPid c).toNat
  sendLine := fun c line =>
    try
      putStr (childStdin c) line
      flush (childStdin c)
      pure true
    catch _ => pure false
  startWait := fun c => liftM (asTask (getLine (childStdout c)) .dedicated)
  hasFinished := fun t => liftM (hasFinished t)
  waitTask := fun t => do
    match ← liftM (rawWait t) with
    | .error _ => pure none
    | .ok line => pure (some line)
  mkRef := fun a => liftM (mkRef a)
  refGet := refGet
  refSet := refSet
  refModify := refModify
  refModifyGet := refModifyGet
  monoMsNow := liftM monoMsNow
  sleep10 := liftM (sleep 10)
  judgeConfig := judgeConfig
  judgeSend := judgeSend
  judgeTrailPath := judgeTrailPath
  judgeAppendRecord := judgeAppendRecord

/-- Hook-bundled `gitCommonDirM`. -/
def gitCommonDirH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (workdir : System.FilePath) : m (Option System.FilePath) := do
  let res ← gitCommonDirM h.pathExists h.isDir h.readFile (workdir / ".git").toString
  pure (res.map System.FilePath.mk)

/-- Hook-bundled `jailPolicyM`. -/
def jailPolicyH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (pol : LungSpec.Jail.Policy) : m LungSpec.Jail.Policy :=
  jailPolicyM
    (fun w => gitCommonDirM h.pathExists h.isDir h.readFile (System.FilePath.mk w / ".git").toString)
    h.pathExists
    pol

/-- Hook-bundled `spawnM`. -/
def spawnH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (childRef : R (Option (Child pyStdio)))
    (pol : LungSpec.Jail.Policy) (jailCfg : Option LungSpec.JailPort.JailConfig)
    (excerptBytes : Option Nat) (script : String) : m (Child pyStdio) :=
  spawnM
    (fun p => h.writeFile p guestSource)
    h.cloudConfigFromEnv
    h.prepareGuestSpawn
    (do pure ((← h.getEnv "HOME").getD ""))
    (fun _ => jailPolicyH h pol)
    (fun cmd args cwd env =>
      h.spawn { toStdioConfig := pyStdio, cmd := cmd, args := args.toArray, cwd := some (System.FilePath.mk cwd), env := env.toArray })
    (fun args =>
      h.spawn { toStdioConfig := pyStdio, cmd := "bwrap", args := args.toArray })
    (fun c => h.refSet childRef (some c))
    pol jailCfg excerptBytes script

/-- Hook-bundled `closeM`. -/
def closeH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio))) : m Unit :=
  closeM (h.refGet childRef) h.killAndWait (h.refSet childRef none)

/-- Hook-bundled `settleM`. -/
def settleH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio))) (v : Verdict) : m Reply :=
  settleM (closeH h childRef) (h.refSet childRef none) v

/-- Hook-bundled `readProcSnapM`. -/
def readProcSnapH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (rootPid : Nat) : m ProcSnap :=
  readProcSnapM
    (fun pid => h.readOpt s!"/proc/{pid}/stat")
    (fun pid => h.readOpt s!"/proc/{pid}/io")
    (fun pid => h.readOpt s!"/proc/{pid}/status")
    (fun pid => h.readDirNamesOpt s!"/proc/{pid}/task")
    (fun pid tid => h.readOpt s!"/proc/{pid}/task/{tid}/children")
    rootPid

/-- Hook-bundled `askProcJudgeM`. -/
def askProcJudgeH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (t : Judge.Thresholds)
    (obs : ProcProgress.Obs) (hist : List ProcProgress.Sample) (w : ProcProgress.Watch) :
    m (List (String × Judge.Judgment)) :=
  askProcJudgeM h.judgeConfig (fun url key b body => h.judgeSend url key b (some body))
    h.judgeTrailPath h.judgeAppendRecord t obs hist w

/-- Create a `Sandbox` over effect ports (`createDirAll`, `mkRef`). -/
def sandboxNewM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {R : Type → Type}
    (createDirAll : String → m Unit)
    (mkRef : ∀ {α : Type}, α → m (R α))
    (cfg : Config m) : m (Sandbox m Child R) := do
  createDirAll cfg.store.toString
  createDirAll cfg.workdir.toString
  pure { cfg, child := ← mkRef none, n := ← mkRef 0, samples := ← mkRef [] }

/-- Hook-bundled `sandboxNewM`. -/
def sandboxNewH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (cfg : Config m) : m (Sandbox m Child R) :=
  sandboxNewM h.createDirAll h.mkRef cfg

/-- Hook-bundled `jailPolicyH` on a `Config`. -/
def configJailPolicyH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (cfg : Config m) : m LungSpec.Jail.Policy :=
  jailPolicyH h cfg.policy

/-- Hook-bundled `spawnH` on a `Sandbox`. -/
def sandboxSpawnH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (sb : Sandbox m Child R) : m (Child pyStdio) :=
  spawnH h guestSource sb.child sb.cfg.policy sb.cfg.jail sb.cfg.excerptBytes (sb.cfg.store / "guest.py").toString

/-- Hook-bundled `closeH` on a `Sandbox`. -/
def sandboxCloseH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (sb : Sandbox m Child R) : m Unit :=
  closeH h sb.child

/-- Hook-bundled `settleH` on a `Sandbox`. -/
def sandboxSettleH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (sb : Sandbox m Child R) (v : Verdict) : m Reply :=
  settleH h sb.child v

/-- Hook-bundled `strikeM`. -/
def strikeH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String)
    (childRef : R (Option (Child pyStdio))) (nRef : R Nat) (samplesRef : R (List ProcProgress.Sample))
    (pol : LungSpec.Jail.Policy) (jailCfg : Option LungSpec.JailPort.JailConfig)
    (excerptBytes : Option Nat) (script : String)
    (procProgressCfg : Bool) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (judgeAsk : Option (ProcProgress.Obs → List ProcProgress.Sample → m (List (String × Judge.Judgment))))
    (timeoutMs : Nat) (code : String) : m Reply :=
  strikeM
    (do match ← h.refGet childRef with | some c => pure c | none => spawnH h guestSource childRef pol jailCfg excerptBytes script)
    h.childPid
    (h.refModifyGet nRef fun n => (n, n + 1))
    h.sendLine
    h.startWait
    h.hasFinished
    h.waitTask
    h.monoMsNow
    (h.getEnv "LUNG_PROC_PROGRESS")
    (h.refGet samplesRef)
    (fun s => h.refModify samplesRef (· ++ [s]))
    (readProcSnapH h)
    (fun obs hist watch =>
      match judgeAsk with
      | some ask => ask obs hist
      | none => askProcJudgeH h thresholds obs hist watch)
    h.sleep10
    (settleH h childRef)
    procProgressCfg wallMs thresholds timeoutMs code

/-- Hook-bundled `strikeH` on a `Sandbox`. -/
def sandboxStrikeH {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle : Type}
    {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (sb : Sandbox m Child R) (code : String) : m Reply :=
  strikeH h guestSource sb.child sb.n sb.samples sb.cfg.policy sb.cfg.jail sb.cfg.excerptBytes
    (sb.cfg.store / "guest.py").toString sb.cfg.procProgress sb.cfg.wallMs sb.cfg.judgeThresholds
    sb.cfg.judgeAsk sb.cfg.timeoutMs code

/-! ### Hook-bundle theorems and non-vacuity witnesses (`PyHooks`) -/

theorem config_policy_store {m : Type → Type} (cfg : Config m) :
    cfg.policy.store = cfg.store.toString := rfl

theorem config_policy_workdir {m : Type → Type} (cfg : Config m) :
    cfg.policy.workdir = cfg.workdir.toString := rfl

theorem config_policy_workReadOnly {m : Type → Type} (cfg : Config m) :
    cfg.policy.workReadOnly = cfg.workReadOnly := rfl

theorem config_policy_network {m : Type → Type} (cfg : Config m) :
    cfg.policy.network = cfg.network := rfl

theorem config_policy_mode {m : Type → Type} (cfg : Config m) :
    cfg.policy.mode = cfg.jailMode := rfl

theorem bwrapArgs_toList {m : Type → Type} (cfg : Config m) (home : String) :
    (bwrapArgs cfg home).toList = LungSpec.Jail.argv cfg.policy home := rfl

theorem sandboxNewM_fields {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {R : Type → Type}
    (createDirAll : String → m Unit)
    (mkRef : ∀ {α : Type}, α → m (R α))
    (cfg : Config m)
    (rc : R (Option (Child pyStdio))) (rn : R Nat) (rs : R (List ProcProgress.Sample))
    (hdir : ∀ p, createDirAll p = pure ())
    (hc : mkRef (none : Option (Child pyStdio)) = pure rc)
    (hn : mkRef (0 : Nat) = pure rn)
    (hs : mkRef ([] : List ProcProgress.Sample) = pure rs) :
    sandboxNewM createDirAll mkRef cfg = pure { cfg, child := rc, n := rn, samples := rs } := by
  simp [sandboxNewM, hdir, hc, hn, hs]

theorem sandboxNewH_fields {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (cfg : Config m)
    (rc : R (Option (Child pyStdio))) (rn : R Nat) (rs : R (List ProcProgress.Sample))
    (hdir : ∀ p, h.createDirAll p = pure ())
    (hc : h.mkRef (none : Option (Child pyStdio)) = pure rc)
    (hn : h.mkRef (0 : Nat) = pure rn)
    (hs : h.mkRef ([] : List ProcProgress.Sample) = pure rs) :
    sandboxNewH h cfg = pure { cfg, child := rc, n := rn, samples := rs } :=
  sandboxNewM_fields h.createDirAll h.mkRef cfg rc rn rs hdir hc hn hs



theorem gitCommonDirH_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (workdir : System.FilePath)
    (hpe : h.pathExists = fun _ => pure false) :
    gitCommonDirH h workdir = pure none := by
  simp [gitCommonDirH, hpe, gitCommonDirM_absent]

theorem jailPolicyH_plain_all_exist {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (pol : LungSpec.Jail.Policy)
    (hpe : h.pathExists = fun _ => pure true)
    (hdir : h.isDir = fun _ => pure true) :
    jailPolicyH h pol = pure (LungSpec.Jail.withGit pol none) := by
  have hgcd : (fun w : String => gitCommonDirM h.pathExists h.isDir h.readFile (System.FilePath.mk w / ".git").toString) =
      fun _ => pure none := by
    funext w
    rw [hpe, hdir]
    exact gitCommonDirM_plain h.readFile (System.FilePath.mk w / ".git").toString
  unfold jailPolicyH
  rw [hgcd, hpe]
  exact jailPolicyM_all_exist none pol

theorem spawnH_container {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (childRef : R (Option (Child pyStdio)))
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = false)
    (jailCfg : Option LungSpec.JailPort.JailConfig) (excerptBytes : Option Nat) (script : String) :
    spawnH h guestSource childRef pol jailCfg excerptBytes script =
      (do
        h.writeFile script guestSource
        let c ← h.spawn (containerProcessArgs pol excerptBytes script)
        h.refSet childRef (some c)
        pure c) := by
  unfold spawnH
  simp [spawnM, hm, containerProcessArgs]

theorem spawnH_no_jail {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (childRef : R (Option (Child pyStdio)))
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = true) (excerptBytes : Option Nat) (script home : String)
    (hc : h.cloudConfigFromEnv = pure none)
    (hhome : h.getEnv "HOME" = pure (some home))
    (hpe : h.pathExists = fun _ => pure true)
    (hdir : h.isDir = fun _ => pure true) :
    spawnH h guestSource childRef pol none excerptBytes script =
      (do
        h.writeFile script guestSource
        let c ← h.spawn (bwrapProcessArgs (LungSpec.Jail.withGit pol none) home excerptBytes script)
        h.refSet childRef (some c)
        pure c) := by
  have hj : jailPolicyH h pol = pure (LungSpec.Jail.withGit pol none) := jailPolicyH_plain_all_exist h pol hpe hdir
  unfold spawnH
  simp [spawnM, hm, hc, hhome, hj, bwrapProcessArgs]

theorem spawnH_direct {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (childRef : R (Option (Child pyStdio)))
    (pol : LungSpec.Jail.Policy) (hm : pol.usesBwrap = true) (j : LungSpec.JailPort.JailConfig) (excerptBytes : Option Nat) (script : String)
    (hprep : h.prepareGuestSpawn = fun _ _ _ _ => pure true) :
    spawnH h guestSource childRef pol (some j) excerptBytes script =
      (do
        h.writeFile script guestSource
        let c ← h.spawn (directProcessArgs pol excerptBytes script)
        h.refSet childRef (some c)
        pure c) := by
  unfold spawnH
  simp [spawnM, hm, hprep, directProcessArgs]

theorem closeH_none {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio)))
    (hget : h.refGet childRef = pure none) :
    closeH h childRef = pure () := by
  unfold closeH
  rw [hget]
  exact closeM_none h.killAndWait (h.refSet childRef none)

theorem closeH_some {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio))) (c : Child pyStdio)
    (hget : h.refGet childRef = pure (some c)) :
    closeH h childRef = (do h.killAndWait c; h.refSet childRef none) := by
  unfold closeH
  rw [hget]
  exact closeM_some c h.killAndWait (h.refSet childRef none)

theorem settleH_late {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio))) (t : Nat) :
    settleH h childRef (late t) = (do closeH h childRef; pure (late t).reply) :=
  settleM_late (closeH h childRef) (h.refSet childRef none) t

theorem settleH_answer_keeps {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (childRef : R (Option (Child pyStdio)))
    (line : String) (hl : line.isEmpty = false) :
    settleH h childRef (answer line) = pure (answer line).reply :=
  settleM_answer_keeps (closeH h childRef) (h.refSet childRef none) line hl

theorem readProcSnapH_missing_root {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (rootPid : Nat)
    (hopt : h.readOpt = fun _ => pure none) :
    readProcSnapH h rootPid = pure {} := by
  unfold readProcSnapH
  simp only [hopt]
  exact readProcSnapM_missing_root _ _ _ _ rootPid

theorem askProcJudgeH_unreachable {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (cfg : JudgeRead.Config) (trail : String)
    (hcfg : h.judgeConfig = pure cfg) (htr : h.judgeTrailPath = pure trail)
    (hsend : ∀ url key b body, h.judgeSend url key b body = pure none)
    (t : Judge.Thresholds) (obs : ProcProgress.Obs) (hist : List ProcProgress.Sample) (w : ProcProgress.Watch) :
    askProcJudgeH h t obs hist w =
      (do
        let js := JudgeSteps.judgmentsOfReply none ProcProgress.questions
        h.judgeAppendRecord trail (ProcProgress.recordOf t obs w js).toJson
        pure js) := by
  unfold askProcJudgeH
  have hs : (fun url key b body => h.judgeSend url key b (some body)) = fun _ _ _ _ => pure none := by
    funext url key b body; exact hsend url key b (some body)
  rw [hcfg, htr, hs]
  exact askProcJudgeM_unreachable cfg trail h.judgeAppendRecord t obs hist w

theorem strikeH_unsent {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String)
    (childRef : R (Option (Child pyStdio))) (nRef : R Nat) (samplesRef : R (List ProcProgress.Sample))
    (pol : LungSpec.Jail.Policy) (jailCfg : Option LungSpec.JailPort.JailConfig)
    (excerptBytes : Option Nat) (script : String)
    (procProgressCfg : Bool) (wallMs : Option Nat) (thresholds : Judge.Thresholds)
    (judgeAsk : Option (ProcProgress.Obs → List ProcProgress.Sample → m (List (String × Judge.Judgment))))
    (timeoutMs : Nat) (code : String) (c : Child pyStdio) (id : Nat)
    (hchild : h.refGet childRef = pure (some c))
    (hn : h.refModifyGet nRef (fun n => (n, n + 1)) = pure id)
    (hsend : h.sendLine = fun _ _ => pure false) :
    strikeH h guestSource childRef nRef samplesRef pol jailCfg excerptBytes script
      procProgressCfg wallMs thresholds judgeAsk timeoutMs code = settleH h childRef unsent := by
  unfold strikeH
  simp only [hchild, hn, hsend, pure_bind]
  exact strikeM_unsent c h.childPid id _ h.hasFinished h.waitTask h.monoMsNow (h.getEnv "LUNG_PROC_PROGRESS")
    (h.refGet samplesRef) (fun s => h.refModify samplesRef (· ++ [s])) (readProcSnapH h) _ h.sleep10
    (settleH h childRef) procProgressCfg wallMs thresholds timeoutMs code

theorem configJailPolicyH_plain_all_exist {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (cfg : Config m)
    (hpe : h.pathExists = fun _ => pure true)
    (hdir : h.isDir = fun _ => pure true) :
    configJailPolicyH h cfg = pure (LungSpec.Jail.withGit cfg.policy none) :=
  jailPolicyH_plain_all_exist h cfg.policy hpe hdir

theorem sandboxSpawnH_container {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (sb : Sandbox m Child R)
    (hm : sb.cfg.jailMode = .container) :
    sandboxSpawnH h guestSource sb =
      (do
        h.writeFile (sb.cfg.store / "guest.py").toString guestSource
        let c ← h.spawn (containerProcessArgs sb.cfg.policy sb.cfg.excerptBytes (sb.cfg.store / "guest.py").toString)
        h.refSet sb.child (some c)
        pure c) := by
  have hpol : sb.cfg.policy.usesBwrap = false := by
    simp [Config.policy, LungSpec.Jail.Policy.usesBwrap, hm]
  exact spawnH_container h guestSource sb.child sb.cfg.policy hpol sb.cfg.jail sb.cfg.excerptBytes
    (sb.cfg.store / "guest.py").toString

theorem sandboxSpawnH_no_jail {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (sb : Sandbox m Child R) (home : String)
    (hm : sb.cfg.jailMode = .bwrap)
    (hnone : sb.cfg.jail = none)
    (hc : h.cloudConfigFromEnv = pure none)
    (hhome : h.getEnv "HOME" = pure (some home))
    (hpe : h.pathExists = fun _ => pure true)
    (hdir : h.isDir = fun _ => pure true) :
    sandboxSpawnH h guestSource sb =
      (do
        h.writeFile (sb.cfg.store / "guest.py").toString guestSource
        let c ← h.spawn (bwrapProcessArgs (LungSpec.Jail.withGit sb.cfg.policy none) home sb.cfg.excerptBytes
          (sb.cfg.store / "guest.py").toString)
        h.refSet sb.child (some c)
        pure c) := by
  have hpol : sb.cfg.policy.usesBwrap = true := by
    simp [Config.policy, LungSpec.Jail.Policy.usesBwrap, hm]
  unfold sandboxSpawnH
  rw [hnone]
  exact spawnH_no_jail h guestSource sb.child sb.cfg.policy hpol sb.cfg.excerptBytes
    (sb.cfg.store / "guest.py").toString home hc hhome hpe hdir

theorem sandboxCloseH_none {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (sb : Sandbox m Child R)
    (hget : h.refGet sb.child = pure none) :
    sandboxCloseH h sb = pure () :=
  closeH_none h sb.child hget

theorem sandboxSettleH_late {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (sb : Sandbox m Child R) (t : Nat) :
    sandboxSettleH h sb (late t) = (do sandboxCloseH h sb; pure (late t).reply) :=
  settleH_late h sb.child t

theorem sandboxStrikeH_unsent {m : Type → Type} [Monad m] [LawfulMonad m]
    {Child : IO.Process.StdioConfig → Type} {Handle : Type} {R : Type → Type} {Tsk : Type}
    (h : PyHooks m Child Handle R Tsk) (guestSource : String) (sb : Sandbox m Child R)
    (code : String) (c : Child pyStdio) (id : Nat)
    (hchild : h.refGet sb.child = pure (some c))
    (hn : h.refModifyGet sb.n (fun n => (n, n + 1)) = pure id)
    (hsend : h.sendLine = fun _ _ => pure false) :
    sandboxStrikeH h guestSource sb code = sandboxSettleH h sb unsent :=
  strikeH_unsent h guestSource sb.child sb.n sb.samples sb.cfg.policy sb.cfg.jail sb.cfg.excerptBytes
    (sb.cfg.store / "guest.py").toString sb.cfg.procProgress sb.cfg.wallMs sb.cfg.judgeThresholds
    sb.cfg.judgeAsk sb.cfg.timeoutMs code c id hchild hn hsend

/-! ### `IO` hook assembly and entrypoints (`ioPyHooks`, `ioSandboxNew`, `ioGitCommonDir`, `ioConfigJailPolicy`, `ioSandboxSpawn`, `ioSandboxClose`, `ioSandboxSettle`, `ioReadProcSnap`, `ioSandboxStrike`) -/

/-- Assemble the `IO` `PyHooks` bundle in `LungSpec.PyStrike` from `Lung.JailPort` and `Lung.Judge` callbacks,
so `impl/Lung/Python.lean` holds no `hooks` definition. -/
def ioPyHooks
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit) :
    PyHooks IO IO.Process.Child IO.FS.Handle IO.Ref (_root_.Task (Except IO.Error String)) :=
  mkPyHooks
    System.FilePath.pathExists
    System.FilePath.isDir
    IO.FS.readFile
    System.FilePath.readDir
    IO.FS.writeFile
    IO.FS.createDirAll
    IO.getEnv
    cloudConfigFromEnv
    prepareGuestSpawn
    IO.Process.spawn
    IO.Process.Child.kill
    IO.Process.Child.wait
    IO.Process.Child.pid
    IO.Process.Child.stdin
    IO.Process.Child.stdout
    IO.FS.Handle.putStr
    IO.FS.Handle.flush
    IO.FS.Handle.getLine
    (@IO.asTask String)
    IO.hasFinished
    IO.wait
    IO.mkRef
    ST.Ref.get
    ST.Ref.set
    ST.Ref.modify
    ST.Ref.modifyGet
    IO.monoMsNow
    IO.sleep
    judgeConfig
    judgeSend
    judgeTrailPath
    judgeAppendRecord

/-- `IO` entrypoint for `sandboxNewH (ioPyHooks ...)`. -/
def ioSandboxNew
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (cfg : Config IO) : IO (Sandbox IO IO.Process.Child IO.Ref) :=
  sandboxNewH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) cfg

/-- `IO` entrypoint for `gitCommonDirH (ioPyHooks ...)`. -/
def ioGitCommonDir
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (workdir : System.FilePath) : IO (Option System.FilePath) :=
  gitCommonDirH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) workdir

/-- `IO` entrypoint for `configJailPolicyH (ioPyHooks ...)`. -/
def ioConfigJailPolicy
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (cfg : Config IO) : IO LungSpec.Jail.Policy :=
  configJailPolicyH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) cfg

/-- `IO` entrypoint for `sandboxSpawnH (ioPyHooks ...)`. -/
def ioSandboxSpawn
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (guestSource : String) (sb : Sandbox IO IO.Process.Child IO.Ref) : IO (IO.Process.Child pyStdio) :=
  sandboxSpawnH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) guestSource sb

/-- `IO` entrypoint for `sandboxCloseH (ioPyHooks ...)`. -/
def ioSandboxClose
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (sb : Sandbox IO IO.Process.Child IO.Ref) : IO Unit :=
  sandboxCloseH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) sb

/-- `IO` entrypoint for `sandboxSettleH (ioPyHooks ...)`. -/
def ioSandboxSettle
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (sb : Sandbox IO IO.Process.Child IO.Ref) (v : Verdict) : IO Reply :=
  sandboxSettleH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) sb v

/-- `IO` entrypoint for `readProcSnapH (ioPyHooks ...)`. -/
def ioReadProcSnap
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (rootPid : Nat) : IO ProcSnap :=
  readProcSnapH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) rootPid

/-- `IO` entrypoint for `sandboxStrikeH (ioPyHooks ...)`. -/
def ioSandboxStrike
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (guestSource : String) (sb : Sandbox IO IO.Process.Child IO.Ref) (code : String) : IO Reply :=
  sandboxStrikeH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) guestSource sb code

theorem ioSandboxNew_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (cfg : Config IO) :
    ioSandboxNew cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord cfg =
      sandboxNewH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) cfg := rfl

theorem ioGitCommonDir_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (workdir : System.FilePath) :
    ioGitCommonDir cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord workdir =
      gitCommonDirH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) workdir := rfl

theorem ioConfigJailPolicy_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (cfg : Config IO) :
    ioConfigJailPolicy cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord cfg =
      configJailPolicyH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) cfg := rfl

theorem ioSandboxSpawn_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (guestSource : String) (sb : Sandbox IO IO.Process.Child IO.Ref) :
    ioSandboxSpawn cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord guestSource sb =
      sandboxSpawnH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) guestSource sb := rfl

theorem ioSandboxClose_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (sb : Sandbox IO IO.Process.Child IO.Ref) :
    ioSandboxClose cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord sb =
      sandboxCloseH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) sb := rfl

theorem ioSandboxSettle_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (sb : Sandbox IO IO.Process.Child IO.Ref) (v : Verdict) :
    ioSandboxSettle cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord sb v =
      sandboxSettleH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) sb v := rfl

theorem ioReadProcSnap_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (rootPid : Nat) :
    ioReadProcSnap cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord rootPid =
      readProcSnapH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) rootPid := rfl

theorem ioSandboxStrike_eq
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (guestSource : String) (sb : Sandbox IO IO.Process.Child IO.Ref) (code : String) :
    ioSandboxStrike cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord guestSource sb code =
      sandboxStrikeH (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord) guestSource sb code := rfl

theorem ioPyHooks_childPid
    (cloudConfigFromEnv : IO (Option LungSpec.JailPort.JailConfig))
    (prepareGuestSpawn : LungSpec.JailPort.JailConfig → String → List String → String → IO Bool)
    (judgeConfig : IO JudgeRead.Config)
    (judgeSend : String → String → UInt32 → Option String → IO (Option Json))
    (judgeTrailPath : IO String)
    (judgeAppendRecord : String → Json → IO Unit)
    (c : IO.Process.Child pyStdio) :
    (ioPyHooks cloudConfigFromEnv prepareGuestSpawn judgeConfig judgeSend judgeTrailPath judgeAppendRecord).childPid c =
      (IO.Process.Child.pid c).toNat := rfl

/- Non-vacuity witnesses for `ioPyHooks` and `io*` entrypoints: -/
example :
    ioSandboxNew (pure none) (fun _ _ _ _ => pure false) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => pure none) (pure "") (fun _ _ => pure ())
      { store := "/s", workdir := "/w" } =
      sandboxNewH (ioPyHooks (pure none) (fun _ _ _ _ => pure false) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => pure none) (pure "") (fun _ _ => pure ()))
        { store := "/s", workdir := "/w" } :=
  ioSandboxNew_eq _ _ _ _ _ _ _

example (sb : Sandbox IO IO.Process.Child IO.Ref) :
    ioSandboxStrike (pure none) (fun _ _ _ _ => pure false) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => pure none) (pure "") (fun _ _ => pure ())
      "guest" sb "1+1" =
      sandboxStrikeH (ioPyHooks (pure none) (fun _ _ _ _ => pure false) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => pure none) (pure "") (fun _ _ => pure ()))
        "guest" sb "1+1" :=
  ioSandboxStrike_eq _ _ _ _ _ _ _ _ _

example (c : IO.Process.Child pyStdio) :
    (ioPyHooks (pure none) (fun _ _ _ _ => pure false) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => pure none) (pure "") (fun _ _ => pure ())).childPid c =
      (IO.Process.Child.pid c).toNat :=
  ioPyHooks_childPid _ _ _ _ _ _ _

/- Non-vacuity witnesses for `PyHooks`, `mkPyHooks`, and `*H`: -/
private def samplePyHooks (line? : Option String := some "{\"ok\":true,\"value\":2,\"stdout\":\"\",\"stderr\":\"\",\"error\":null}") :
    PyHooks (Except String) (fun _ => String) Unit (fun α => α) Unit :=
  mkPyHooks (m := Except String) (base := Id)
    (pathExists := fun _ => false)
    (isDir := fun _ => false)
    (readFile := fun _ => Except.error "enoent")
    (readDir := fun _ => Except.ok #[])
    (writeFile := fun _ _ => Except.ok ())
    (createDirAll := fun _ => Except.ok ())
    (getEnv := fun _ => none)
    (cloudConfigFromEnv := Except.ok none)
    (prepareGuestSpawn := fun _ _ _ _ => Except.ok false)
    (spawn := fun sa => Except.ok sa.cmd)
    (killChild := fun _ => Except.ok ())
    (waitChild := fun _ => Except.ok 0)
    (childPid := fun _ => 10)
    (childStdin := fun _ => ())
    (childStdout := fun _ => ())
    (putStr := fun _ _ => Except.ok ())
    (flush := fun _ => Except.ok ())
    (getLine := fun _ => Except.ok "")
    (asTask := fun _ _ => ())
    (hasFinished := fun _ => true)
    (rawWait := fun _ => match line? with | some l => Except.ok l | none => Except.error "eof")
    (mkRef := fun a => a)
    (refGet := fun x => Except.ok x)
    (refSet := fun _ _ => Except.ok ())
    (refModify := fun _ _ => Except.ok ())
    (refModifyGet := fun x f => Except.ok (f x).1)
    (monoMsNow := 0)
    (sleep := fun _ => ())
    (judgeConfig := Except.ok ⟨"m", "u", "k", 10000000000⟩)
    (judgeSend := fun _ _ _ _ => Except.ok none)
    (judgeTrailPath := Except.ok "/tmp/trail.jsonl")
    (judgeAppendRecord := fun _ _ => Except.ok ())

example : gitCommonDirH (samplePyHooks) "/w" = .ok none := by
  have hpe : (samplePyHooks).pathExists = fun _ => pure false := rfl
  exact gitCommonDirH_absent samplePyHooks "/w" hpe

example : (match jailPolicyH (samplePyHooks) { store := "/s", workdir := "/w", protect := ["/missing"] } with
    | .ok p => p.protect
    | .error _ => ["err"]) = [] := rfl

#guard spawnH (samplePyHooks) "guest" (none : Option String) { store := "/s", workdir := "/w" } none none "/s/guest.py" ==
    .ok "bwrap"
#guard spawnH (samplePyHooks) "guest" (none : Option String) { store := "/s", workdir := "/w", mode := .container } none none "/s/guest.py" ==
    .ok LungSpec.Jail.guestCmd

example : closeH (samplePyHooks) (none : Option String) = .ok () := rfl

example : (match settleH (samplePyHooks) (none : Option String) (late 5000) with
    | .ok r => r.ok
    | .error _ => true) = false := rfl

example : readProcSnapH (samplePyHooks) 10 = .ok {} := rfl

example : askProcJudgeH (samplePyHooks) Judge.Thresholds.default { kind := .strike, elapsedMs := 100 } [] {} =
    .ok (JudgeSteps.judgmentsOfReply none ProcProgress.questions) := rfl

#guard (match strikeH (samplePyHooks) "guest" (some "bwrap") 1 [] { store := "/s", workdir := "/w" } none none
      "/s/guest.py" false none Judge.Thresholds.default none 1000 "1+1" with
    | .ok r => r.ok
    | .error _ => false) == true

#guard (bwrapArgs (m := Except String) { store := "/s", workdir := "/w" } "/home/u").toList ==
    LungSpec.Jail.argv { store := "/s", workdir := "/w" } "/home/u"

example : (match sandboxNewH (samplePyHooks) { store := "/s", workdir := "/w" } with
    | .ok sb => sb.cfg.store.toString
    | .error _ => "") = "/s" := rfl

#guard (match sandboxStrikeH (samplePyHooks) "guest"
      { cfg := { store := "/s", workdir := "/w" }, child := some "bwrap", n := 1, samples := [] } "1+1" with
    | .ok r => r.ok
    | .error _ => false) == true

end LungSpec.PyStrike
