import Std.Time
import LungSpec.Policy
/-! # The call breaker as a spec (decision 0007: the deciding leaves the handler)

`LungSpec.Policy.allow` always held the arithmetic (a call is permitted only while the window holds fewer than `cap`). What stayed in the
handler (`Lung.Breaker.check`) was everything around it: how the cap is read from the environment (a junk value means the default), how
the log text is read (junk lines do not count), what is written for a permitted call, and what a refusal says. It is all here, pure and
total; the handler only reads the environment, the clock and the log file, hands the text to `permit`, and appends the line it returns.

* `permit capEnv logText now` is the whole decision: `ok line` (append exactly `line`) or `error why`.
* **Bounded** (`permit_bounded`): when a call is permitted, the log read back with that call in it holds at most `cap` calls in the window.
* **Over every execution** (`Reach`, `reach_bounded`): from an empty log, with a clock that never goes back, no sequence of permitted calls
  ever leaves more than `cap` in the window; `permit_zero_cap`: a cap of zero permits nothing.
* A refusal names the count and the cap it was refused at (`refusal_names`).

Not proved: that the digits written are the digits read back (`String.toNat?` has no round-trip lemma in core; the golden test
`impl/Lung/FinishCheck.lean` pins it, and `scripts/test_breaker.sh` runs it end to end); that read-then-append is atomic across processes (two
processes can read the same log and both be permitted: the bound holds per decision, not under a race); that the clock is honest. -/
namespace LungSpec.Breaker
open LungSpec.Policy

/-! ## Pure path selection and monadic orchestration -/

/-- The breaker log path from `LUNG_HOME` and `HOME`: `LUNG_HOME/calls.log`, else `(HOME or ".")/.lung/calls.log`. -/
def logPathOf (lungHome home : Option String) : String :=
  (lungHome.getD ((home.getD ".") ++ "/.lung")) ++ "/calls.log"

theorem logPathOf_lungHome (h : String) (home : Option String) :
    logPathOf (some h) home = h ++ "/calls.log" := rfl

theorem logPathOf_home (home : String) :
    logPathOf none (some home) = home ++ "/.lung/calls.log" := by
  simp [logPathOf, String.append_assoc]

theorem logPathOf_fallback :
    logPathOf none none = "./.lung/calls.log" := rfl

/-- The window: one hour, in milliseconds. -/
def windowMs : Nat := 3600000

/-- The cap when `LUNG_CALLS_PER_HOUR` is unset or not a natural number. -/
def defaultCap : Nat := 300


/-- The cap the environment setting means: a natural number, else the default. -/
def capOf (env : Option String) : Nat := (env.bind String.toNat?).getD defaultCap

/-- One log line: a timestamp, or nothing (junk and blank lines do not count). -/
def readLine (l : String) : Option Nat := l.trimAscii.toString.toNat?

/-- The timestamps a list of lines holds. -/
def parseLines (ls : List String) : List Nat := ls.filterMap readLine

theorem parseLines_append (a b : List String) : parseLines (a ++ b) = parseLines a ++ parseLines b := by
  simp [parseLines, List.filterMap_append]

/-- A line that is not a number (junk, blank) adds nothing to what the log holds. -/
theorem parseLines_junk (l : String) (a b : List String) (h : readLine l = none) : parseLines (a ++ l :: b) = parseLines (a ++ b) := by
  simp [parseLines, List.filterMap_append, h]

/-- The timestamps a log text holds: one per line. -/
def parseLog (text : String) : List Nat := parseLines (text.splitOn "\n")

/-- What a permitted call writes. -/
def line (now : Nat) : String := toString now ++ "\n"

/-- What a refused call says: `n` calls already in the last hour, at cap `cap`. -/
def refusal (n cap : Nat) : String :=
  "call breaker open: " ++ toString n ++ " model calls in the last hour on this machine (cap " ++ toString cap ++ "; LUNG_CALLS_PER_HOUR)"

/-- **The decision.** `ok line` when the call is permitted (the handler appends `line`), `error why` when it is refused. -/
def permit (capEnv : Option String) (logText : String) (now : Nat) : Except String String :=
  let cap := capOf capEnv
  let log := parseLog logText
  if allow log now windowMs cap then .ok (line now) else .error (refusal (recent log now windowMs) cap)

theorem permit_ok_iff (capEnv : Option String) (logText : String) (now : Nat) :
    (∃ l, permit capEnv logText now = .ok l) ↔ recent (parseLog logText) now windowMs < capOf capEnv := by
  unfold permit
  by_cases h : allow (parseLog logText) now windowMs (capOf capEnv) = true
  · have h2 := h
    simp only [allow, decide_eq_true_eq] at h2
    simp only [h]
    constructor
    · intro _; exact h2
    · intro _; exact ⟨_, rfl⟩
  · have h2 : ¬ recent (parseLog logText) now windowMs < capOf capEnv := by simpa [allow] using h
    simp only [h]
    constructor
    · intro ⟨_, e⟩; cases e
    · intro hh; exact absurd hh h2

/-- **Bounded**: a permitted call leaves the log, read back with the call in it, within the cap. -/
theorem permit_bounded (capEnv : Option String) (logText : String) (now : Nat) (l : String)
    (h : permit capEnv logText now = .ok l) : recent (now :: parseLog logText) now windowMs ≤ capOf capEnv := by
  have hh : allow (parseLog logText) now windowMs (capOf capEnv) = true := by
    unfold permit at h
    by_cases ha : allow (parseLog logText) now windowMs (capOf capEnv) = true
    · exact ha
    · simp [ha] at h
  exact allow_bounded _ _ _ _ hh

/-- An permitted call writes exactly its timestamp and a newline. -/
theorem permit_writes (capEnv : Option String) (logText : String) (now : Nat) (l : String)
    (h : permit capEnv logText now = .ok l) : l = line now := by
  unfold permit at h
  by_cases ha : allow (parseLog logText) now windowMs (capOf capEnv) = true
  · simpa [ha] using h.symm
  · simp [ha] at h

/-- **An unset or junk cap setting means the default**, never "no cap" and never zero. -/
theorem capOf_default (env : Option String) (h : env.bind String.toNat? = none) : capOf env = defaultCap := by
  simp [capOf, h]

/-- **A cap of zero permits nothing.** -/
theorem permit_zero_cap (capEnv : Option String) (logText : String) (now : Nat) (h : capOf capEnv = 0) :
    ∃ why, permit capEnv logText now = .error why := by
  unfold permit
  simp [h, allow_zero_cap]

/-- A refusal names the number of calls it counted and the cap it applied. -/
theorem refusal_names (n cap : Nat) :
    (∃ x y, refusal n cap = x ++ toString n ++ y) ∧ (∃ x y, refusal n cap = x ++ toString cap ++ y) :=
  ⟨⟨"call breaker open: ", " model calls in the last hour on this machine (cap " ++ toString cap ++ "; LUNG_CALLS_PER_HOUR)", by
      simp only [refusal, String.append_assoc]⟩,
   ⟨"call breaker open: " ++ toString n ++ " model calls in the last hour on this machine (cap ", "; LUNG_CALLS_PER_HOUR)", by
      simp only [refusal, String.append_assoc]⟩⟩

/-! ## Over every execution -/

/-- A later clock sees no more of the log in its window. -/
theorem recent_mono (log : List Nat) (w now now' : Nat) (h : now ≤ now') : recent log now' w ≤ recent log now w := by
  unfold recent
  induction log with
  | nil => simp
  | cons t r ih =>
    simp only [List.filter_cons]
    by_cases h1 : now' ≤ t + w
    · have h0 : now ≤ t + w := Nat.le_trans h h1
      simp [h1, h0]; exact ih
    · by_cases h0 : now ≤ t + w
      · simp [h1, h0]; omega
      · simp [h1, h0]; exact ih

/-- The log after one decision (the model of the file): the call is recorded when permitted. -/
def record (log : List Nat) (now cap : Nat) : List Nat := if allow log now windowMs cap then now :: log else log

/-- Reachable (log, last clock reading) pairs under a cap: from empty, every call at a clock that has not gone back. -/
inductive Reach (cap : Nat) : List Nat → Nat → Prop
  | start (now : Nat) : Reach cap [] now
  | call {log : List Nat} {now : Nat} (now' : Nat) : Reach cap log now → now ≤ now' → Reach cap (record log now' cap) now'

/-- **The breaker never permits more than `cap` calls in any hour**, in every execution: after any sequence of calls, the window at the
last clock reading holds at most `cap`. (A call that is refused changes nothing.) -/
theorem reach_bounded (cap : Nat) {log : List Nat} {now : Nat} (h : Reach cap log now) : recent log now windowMs ≤ cap := by
  induction h with
  | start now => simp [recent]
  | @call log now now' _ hle ih =>
    unfold record
    by_cases ha : allow log now' windowMs cap = true
    · simp only [ha, ite_true]; exact allow_bounded _ _ _ _ ha
    · simp only [ha]
      exact Nat.le_trans (recent_mono log windowMs now now' hle) ih

/-! ## Monadic orchestration over effect ports -/

/-- Resolve the breaker log path from the `getEnv` port. -/
def logPathM {m : Type → Type} [Monad m] (getEnv : String → m (Option String)) : m String := do
  pure (logPathOf (← getEnv "LUNG_HOME") (← getEnv "HOME"))

theorem logPathM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (lh h : Option String)
    (hlh : getEnv "LUNG_HOME" = pure lh) (hh : getEnv "HOME" = pure h) :
    logPathM getEnv = pure (logPathOf lh h) := by
  simp [logPathM, hlh, hh]

/-- **Check and record one call at `path`** against `capEnv`: ensure the parent directory, read the current time and
log text (empty when missing), ask `permit`, and append the returned line iff permitted. -/
def checkAtM {m : Type → Type} [Monad m]
    (mkParent : m Unit)
    (nowMs : m Nat)
    (readLog : m String)
    (appendLine : String → m Unit)
    (capEnv : Option String) : m (Except String Unit) := do
  mkParent
  let now ← nowMs
  let text ← readLog
  match permit capEnv text now with
  | .ok l =>
    appendLine l
    pure (.ok ())
  | .error why => pure (.error why)

/-- **Check and record one call** using the `getEnv` port for `LUNG_CALLS_PER_HOUR`, `LUNG_HOME`, and `HOME`. -/
def checkM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (checkAt : Option String → String → m (Except String Unit)) : m (Except String Unit) := do
  checkAt (← getEnv "LUNG_CALLS_PER_HOUR") (← logPathM getEnv)

theorem checkAtM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (mkParent : m Unit) (nowMs : m Nat) (readLog : m String) (appendLine : String → m Unit)
    (capEnv : Option String) (now : Nat) (text l : String)
    (hmk : mkParent = pure ()) (hnow : nowMs = pure now) (hread : readLog = pure text)
    (hp : permit capEnv text now = .ok l) :
    checkAtM mkParent nowMs readLog appendLine capEnv = (appendLine l >>= fun _ => pure (.ok ())) := by
  simp [checkAtM, hmk, hnow, hread, hp]

theorem checkAtM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (mkParent : m Unit) (nowMs : m Nat) (readLog : m String) (appendLine : String → m Unit)
    (capEnv : Option String) (now : Nat) (text why : String)
    (hmk : mkParent = pure ()) (hnow : nowMs = pure now) (hread : readLog = pure text)
    (hp : permit capEnv text now = .error why) :
    checkAtM mkParent nowMs readLog appendLine capEnv = pure (.error why) := by
  simp [checkAtM, hmk, hnow, hread, hp]

theorem checkAtM_bounded (capEnv : Option String) (now : Nat) (text : String)
    (h : checkAtM (m := Id) (pure ()) (pure now) (pure text) (fun _ => pure ()) capEnv = pure (.ok ())) :
    recent (now :: parseLog text) now windowMs ≤ capOf capEnv := by
  unfold checkAtM at h
  cases hp : permit capEnv text now with
  | ok l => exact permit_bounded capEnv text now l hp
  | error why => simp [hp] at h

theorem checkM_calls {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (checkAt : Option String → String → m (Except String Unit))
    (capEnv lh h : Option String)
    (hcap : getEnv "LUNG_CALLS_PER_HOUR" = pure capEnv)
    (hlh : getEnv "LUNG_HOME" = pure lh)
    (hh : getEnv "HOME" = pure h) :
    checkM getEnv checkAt = checkAt capEnv (logPathOf lh h) := by
  simp [checkM, logPathM, hcap, hlh, hh]


/-! ## Hook-bundle assembly and `IO` wrappers (`BreakerHooks`, `logPathH`, `checkAtH`, `checkH`, `ioHooks`) -/

/-- Effect ports for the call breaker (`IO` or a deterministic test monad). -/
structure BreakerHooks (m : Type → Type) where
  getEnv       : String → m (Option String)
  createDirAll : System.FilePath → m Unit
  nowMs        : m Nat
  pathExists   : System.FilePath → m Bool
  readFile     : System.FilePath → m String
  appendFile   : System.FilePath → String → m Unit

/-- Assemble a `BreakerHooks` bundle from its effect ports. -/
def mkBreakerHooks {m : Type → Type}
    (getEnv : String → m (Option String))
    (createDirAll : System.FilePath → m Unit)
    (nowMs : m Nat)
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (appendFile : System.FilePath → String → m Unit) : BreakerHooks m :=
  { getEnv, createDirAll, nowMs, pathExists, readFile, appendFile }

/-- Resolve the breaker log path from `h.getEnv`. -/
def logPathH {m : Type → Type} [Monad m] (h : BreakerHooks m) : m System.FilePath := do
  pure (← logPathM h.getEnv)

/-- Check and record one call at `path` against `capEnv` through `h`. -/
def checkAtH {m : Type → Type} [Monad m] (h : BreakerHooks m)
    (capEnv : Option String) (path : System.FilePath) : m (Except String Unit) :=
  checkAtM
    (h.createDirAll (path.parent.getD "."))
    h.nowMs
    (do if ← h.pathExists path then h.readFile path else pure "")
    (h.appendFile path)
    capEnv

/-- Check and record one call using `h.getEnv` and `checkAtH h`. -/
def checkH {m : Type → Type} [Monad m] (h : BreakerHooks m) : m (Except String Unit) :=
  checkM h.getEnv (fun cap p => checkAtH h cap p)

theorem logPathH_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : BreakerHooks m) (lh home : Option String)
    (hlh : h.getEnv "LUNG_HOME" = pure lh) (hh : h.getEnv "HOME" = pure home) :
    logPathH h = pure (System.FilePath.mk (logPathOf lh home)) := by
  simp [logPathH, logPathM, hlh, hh]

theorem checkAtH_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : BreakerHooks m) (capEnv : Option String) (path : System.FilePath)
    (existsB : Bool) (now : Nat) (text l : String)
    (hmk : h.createDirAll (path.parent.getD ".") = pure ())
    (hnow : h.nowMs = pure now)
    (hex : h.pathExists path = pure existsB)
    (hread : existsB = true → h.readFile path = pure text)
    (htext : existsB = false → text = "")
    (hp : permit capEnv text now = .ok l) :
    checkAtH h capEnv path = (h.appendFile path l >>= fun _ => pure (.ok ())) := by
  cases existsB with
  | false =>
    have ht : text = "" := htext rfl
    subst ht
    refine checkAtM_ok _ _ _ _ capEnv now "" l hmk hnow ?_ hp
    simp [hex]
  | true =>
    have hr : h.readFile path = pure text := hread rfl
    refine checkAtM_ok _ _ _ _ capEnv now text l hmk hnow ?_ hp
    simp [hex, hr]

theorem checkAtH_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : BreakerHooks m) (capEnv : Option String) (path : System.FilePath)
    (existsB : Bool) (now : Nat) (text why : String)
    (hmk : h.createDirAll (path.parent.getD ".") = pure ())
    (hnow : h.nowMs = pure now)
    (hex : h.pathExists path = pure existsB)
    (hread : existsB = true → h.readFile path = pure text)
    (htext : existsB = false → text = "")
    (hp : permit capEnv text now = .error why) :
    checkAtH h capEnv path = pure (.error why) := by
  cases existsB with
  | false =>
    have ht : text = "" := htext rfl
    subst ht
    refine checkAtM_error _ _ _ _ capEnv now "" why hmk hnow ?_ hp
    simp [hex]
  | true =>
    have hr : h.readFile path = pure text := hread rfl
    refine checkAtM_error _ _ _ _ capEnv now text why hmk hnow ?_ hp
    simp [hex, hr]

theorem checkAtH_bounded (h : BreakerHooks Id) (capEnv : Option String) (path : System.FilePath)
    (text : String)
    (htext : text = if Id.run (h.pathExists path) then Id.run (h.readFile path) else "")
    (hok : checkAtH h capEnv path = pure (.ok ())) :
    recent (Id.run h.nowMs :: parseLog text) (Id.run h.nowMs) windowMs ≤ capOf capEnv := by
  apply checkAtM_bounded capEnv (Id.run h.nowMs) text
  have hunit : h.createDirAll (path.parent.getD ".") = pure () := rfl
  have hnow : h.nowMs = pure (Id.run h.nowMs) := rfl
  have hread : (do if ← h.pathExists path then h.readFile path else pure "") = pure text := by
    subst htext
    cases h.pathExists path <;> rfl
  have happ : h.appendFile path = fun _ => pure () := funext (fun _ => rfl)
  unfold checkAtH at hok
  rw [hunit, hnow, hread, happ] at hok
  exact hok

theorem checkH_calls {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : BreakerHooks m) (capEnv lh home : Option String)
    (hcap : h.getEnv "LUNG_CALLS_PER_HOUR" = pure capEnv)
    (hlh : h.getEnv "LUNG_HOME" = pure lh)
    (hh : h.getEnv "HOME" = pure home) :
    checkH h = checkAtH h capEnv (logPathOf lh home) := by
  exact checkM_calls h.getEnv (fun cap p => checkAtH h cap p) capEnv lh home hcap hlh hh

/-- Concrete `IO` binding of `BreakerHooks` over `IO.getEnv`, `IO.FS`, and `Std.Time.Timestamp.now`. -/
def ioHooks : BreakerHooks IO :=
  mkBreakerHooks
    (fun k => IO.getEnv k)
    IO.FS.createDirAll
    (do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat)
    (fun p => p.pathExists)
    IO.FS.readFile
    (fun path line => do
      let h ← IO.FS.Handle.mk path .append
      h.putStr line
      h.flush)

/-- Concrete `IO` breaker log path (`LUNG_HOME/calls.log`, else `(HOME or ".")/.lung/calls.log`). -/
def ioLogPath : IO System.FilePath :=
  logPathH ioHooks

/-- Concrete `IO` check-and-record at `path` against `capEnv`. -/
def ioCheckAt (capEnv : Option String) (path : System.FilePath) : IO (Except String Unit) :=
  checkAtH ioHooks capEnv path

/-- Concrete `IO` check-and-record using `LUNG_CALLS_PER_HOUR`, `LUNG_HOME`, and `HOME`. -/
def ioCheck : IO (Except String Unit) :=
  checkH ioHooks

theorem ioLogPath_eq : ioLogPath = logPathH ioHooks := rfl

theorem ioCheckAt_eq (capEnv : Option String) (path : System.FilePath) :
    ioCheckAt capEnv path = checkAtH ioHooks capEnv path := rfl

theorem ioCheck_eq : ioCheck = checkH ioHooks := rfl

/-- Non-vacuity: `logPathH`, `checkAtH`, and `checkH` witness concrete `Id` hooks and `ioLogPath_eq`/`ioCheck_eq`. -/
example :
    let h : BreakerHooks Id :=
      mkBreakerHooks
        (fun k => if k == "LUNG_CALLS_PER_HOUR" then some "1" else if k == "LUNG_HOME" then some "/l" else some "/h")
        (fun _ => ())
        1000
        (fun _ => false)
        (fun _ => "")
        (fun _ _ => ())
    logPathH h = System.FilePath.mk "/l/calls.log" ∧
      checkH h = checkAtH h (some "1") "/l/calls.log" ∧
      ioLogPath = logPathH ioHooks ∧
      ioCheck = checkH ioHooks := by
  refine ⟨rfl, ?_, ioLogPath_eq, ioCheck_eq⟩
  exact checkH_calls _ (some "1") (some "/l") (some "/h") rfl rfl rfl

end LungSpec.Breaker
