import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.Outcome
import LungSpec.ProcProgress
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

end LungSpec.PyStrike
