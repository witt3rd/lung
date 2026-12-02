import LungSpec.Requeue
import LungSpec.BlockDigest
import LungSpec.QueueCli
import LungSpec.Alerts
import LeanJson.Compat
/-! # BlocksProgram: `lung-queue blocks` as a program the interpreter only performs

`blocksWith` (`impl/Lung/PoolQueue.lean`) used to write the SEQUENCE of the verb: read the outcomes, read the cursor, digest, fetch the original of each wanted block one at a time, plan, send until the first failure, render, alert, settle, save the cursor. The pieces were specified (`BlockDigest`, `Requeue`); the order was not. Here the order is a value: a `Prog`, a tree whose nodes are `Act`s (what the program asks of the world, each with the type of its answer) and whose branches are the continuations on the answer. The interpreter performs the act it is shown and hands the answer to the continuation; it decides nothing. `exec` runs the same program against an ORACLE (a total function from acts to answers) and records what was done (`Seen`): the theorems are about that trace.

Nothing here names a host, a project, a person or a chat service; the queue is the pool's (`queueName`), the alert command and the retry kinds are the operator's flags.

Theorems:
* `fetchAll_exec`, `bodyOf_error`: the originals are fetched one at a time, in the order of the wanted ids, and a failed fetch is `none`.
* `sendTrace_ok`, `sendTrace_stops`, `sendAll_exec`: when every send succeeds each is made, in order; at the first failed send the trace ends with it and no later send is made, and what was sent before it is a prefix of the list; `sendAll` does what `sendTrace` says.
* `report_saves_iff`, `report_alert_only_ten`, `report_failed_alert`, `report_exit_kept`, `report_no_fetch_send`: the cursor is saved exactly when no alert failed; the alert runs only when the exit would be 10 and the operator gave a command; a failed alert exits 11, anything else exits the report's own code; the end of a run fetches and sends nothing.
* `blocks_outcomes_error`, `withCursor_refused`: an unreadable store ends the run after one line on stderr with the error's exit code; a cursor file that holds no cursor ends it with the refusal, before any fetch, send, alert or save.
* `run_ofOracle`: performing a program through the ports of an oracle gives the value `exec` computes (the interpreter runs the program the theorems speak of).
* `planned_off_quiet`: without `--requeue` no original is fetched and nothing is sent.
Each has a witness over small concrete rows (`witness_*`). -/
namespace LungSpec
namespace BlocksProgram
open LeanJson.Compat BlockDigest Requeue QueueCli

/-- The queue whose finished items `blocks` digests. -/
def queueName : String := "pool"

/-- What the program asks of the world, with the type of the answer. -/
inductive Act : Type → Type where
  | outcomes : Act (Except Err (List String))
  | snapshot : Act (Except Err (List String))
  | readCursor (file : String) : Act (Option String)
  | original (msg : Nat) : Act (Except Err String)
  | send (id body : String) : Act (Except Err (Option Nat))
  | out (text : String) : Act Unit
  | errLine (text : String) : Act Unit
  | alert (cmd text : String) : Act Bool
  | save (file : String) (cursor : Nat × Nat) : Act Unit
  | nowMs : Act Nat

/-- A program: finished with a value, or one act and what follows each answer. -/
inductive Prog (α : Type) : Type 1 where
  | done (a : α)
  | step {β : Type} (a : Act β) (k : β → Prog α)

/-- What a run did, with the answer that decided anything (a send's and an alert's success). -/
inductive Seen where
  | outcomes
  | snapshot
  | readCursor (file : String)
  | original (msg : Nat)
  | send (id body : String) (ok : Bool)
  | out (text : String)
  | errLine (text : String)
  | alert (cmd text : String) (ok : Bool)
  | save (file : String) (cursor : Nat × Nat)
  | nowMs
  deriving Repr, DecidableEq

def Act.seen : {β : Type} → Act β → β → Seen
  | _, .outcomes, _ => .outcomes
  | _, .snapshot, _ => .snapshot
  | _, .readCursor f, _ => .readCursor f
  | _, .original m, _ => .original m
  | _, .send i b, r => .send i b (match r with | .ok _ => true | .error _ => false)
  | _, .out t, _ => .out t
  | _, .errLine t, _ => .errLine t
  | _, .alert c t, r => .alert c t r
  | _, .save f c, _ => .save f c
  | _, .nowMs, _ => .nowMs

/-- Sequential composition of `Prog` computations. -/
def Prog.bind {α γ : Type} : Prog α → (α → Prog γ) → Prog γ
  | .done a, k => k a
  | .step act f, k => .step act fun x => (f x).bind k

/-- Run a program against an oracle: the trace of what it did, and its value. -/
def exec (w : ∀ {β : Type}, Act β → β) {α : Type} : Prog α → List Seen × α
  | .done a => ([], a)
  | .step a k => ((a.seen (w a)) :: (exec w (k (w a))).1, (exec w (k (w a))).2)

/-- An original that was fetched is a body only if it reads as one; a failed fetch is none. -/
def bodyOf : Except Err String → Option String
  | .ok t => readBody (ofLine t)
  | .error _ => none

theorem bodyOf_error (e : Err) : bodyOf (.error e) = none := rfl

/-- Fetch the originals one at a time, in order; the continuation gets the bodies, none for a failed fetch. -/
def fetchAll : List Nat → (List (Option String) → Prog Nat) → Prog Nat
  | [], k => k []
  | m :: ms, k => .step (.original m) fun r => fetchAll ms fun bs => k (bodyOf r :: bs)

/-- What sending a list does: each send in order, and the first failure (none: all sent). -/
def sendTrace (w : ∀ {β : Type}, Act β → β) : List (String × String) → List Seen × Option Err
  | [] => ([], none)
  | (n, b) :: rest =>
    match w (Act.send n b) with
    | .ok _ => let t := sendTrace w rest; (.send n b true :: t.1, t.2)
    | .error e => ([.send n b false], some e)

/-- Send in order until the first failure; nothing is sent after it. -/
def sendAll : List (String × String) → (Option Err → Prog Nat) → Prog Nat
  | [], k => k none
  | (n, b) :: rest, k => .step (.send n b) fun
    | .ok _ => sendAll rest k
    | .error e => k (some e)

/-- The end of a run that sent everything: the text, the alert when it is due, the cursor when `settle` says so, the exit. -/
def report (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) : Prog Nat :=
  let text := renderR o.requeue d ps
  let code := exitR o.requeue d ps
  let fin : Option Bool → Prog Nat := fun a =>
    if (settle code a).2 then .step (.save file d.cursor) fun _ => .done (settle code a).1 else .done (settle code a).1
  .step (.out text) fun _ =>
    match alertOf o code with
    | some cmd => .step (.alert cmd text) fun ok => fin (some ok)
    | none => fin none

/-- Fetch, plan, send, then report: a failed send ends the run with the store's error. -/
def planned (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) (d : Digest) : Prog Nat :=
  fetchAll (wanted o d) fun bodies =>
    let f := planner (kindsOf o.kinds)
    sendAll (sendsOf f o d bodies) fun failed =>
      match failed with
      | some e => .step (.errLine e.message) fun _ => .done e.exit
      | none => report file o d (planAllBy f d.blocked bodies)

/-- What stderr says when the cursor file holds no cursor. -/
def cursorRefusal (file : String) : String := s!"lung-queue: the cursor file {file} does not hold a cursor (AT_MICROSECONDS MSGID)"

/-- From the decoded rows and the cursor file's text: refuse a file that holds no cursor, say it when an old cursor was migrated, digest, go on. -/
def withCursor (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) (js : List Json) (saved : Option String) : Prog Nat :=
  match startCursor saved js with
  | none => .step (.errLine (cursorRefusal file)) fun _ => .done exitRefused
  | some (cur, migrated) =>
    if migrated then .step (.out (migratedLine cur)) fun _ => planned planner file o (digest cur js)
    else planned planner file o (digest cur js)

/-- `lung-queue blocks`: read the outcomes (an error ends the run), read the cursor file, then `withCursor`. -/
def blocks (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) : Prog Nat :=
  .step .outcomes fun
    | .error e => .step (.errLine e.message) fun _ => .done e.exit
    | .ok ls => .step (.readCursor file) fun saved => withCursor planner file o (ls.map ofLine) saved

/-- Format one operational alert from `LungSpec.Alerts.Alert` as a single line. -/
def alertLine (a : Alerts.Alert) : String :=
  s!"alert: {a.kind.name} host={a.host} at={a.atMs} detail={a.detail}"

/-- Evaluate operational alerts (`LungSpec.Alerts.evaluate`: idle-with-ready, hung ticks, silent hosts) into lines. -/
def operationalAlertLines (hosts : List String) (events : List TickEvent.TickEvent)
    (hangs : List Alerts.HangEvent) (nowMs silencePeriodMs : Nat) : List String :=
  (Alerts.evaluate hosts events hangs nowMs silencePeriodMs).map alertLine

/-- Emit a list of lines through `.out` in order, then continue with `k`. -/
def outLines {α : Type} : List String → Prog α → Prog α
  | [], k => k
  | l :: ls, k => .step (.out l) fun _ => outLines ls k

/-- Run operational alerts through `.out` and `.alert`: returns 0 when quiet, 10 when alerted, 11 when the alert command fails. -/
def operationalAlertsProg (o : BlocksOpts) (hosts : List String)
    (events : List TickEvent.TickEvent) (hangs : List Alerts.HangEvent)
    (nowMs silencePeriodMs : Nat) : Prog Nat :=
  let lines := operationalAlertLines hosts events hangs nowMs silencePeriodMs
  if lines.isEmpty then
    .done 0
  else
    outLines lines <|
      match o.alert with
      | none => .done 10
      | some cmd => .step (.alert cmd (String.intercalate "\n" lines)) fun ok => .done (if ok then 10 else 11)

/-- Combine the exit code after exhausted snapshot items with the operational alerts exit code. -/
def combineOperationalExit (afterExhausted opCode : Nat) : Nat :=
  if opCode == 11 then 11
  else if afterExhausted == 0 then opCode
  else afterExhausted

/-- Base exit codes (2: cursor refused, 3: store unreachable/refused, 11: base alert failed) that skip snapshot and operational alerts. -/
def isFatalBaseExit (code : Nat) : Bool :=
  code == 2 || code == 3 || code == 11

/-- Post-`blocks` phase: surface exhausted live snapshot items (`exhausted = true`) and operational alerts (`Alerts.evaluate`). -/
def afterBlocks (o : BlocksOpts) (hosts : List String)
    (events : List TickEvent.TickEvent) (hangs : List Alerts.HangEvent)
    (silencePeriodMs baseCode : Nat) : Prog Nat :=
  if isFatalBaseExit baseCode then
    .done baseCode
  else
    .step .snapshot fun snapRes =>
      let exhausted := match snapRes with
        | .error _ => []
        | .ok lines => exhaustedRows (lines.map ofLine)
      let afterExhausted := exitWithExhausted baseCode exhausted
      outLines (exhausted.map exhaustedLine) <|
        if hosts.isEmpty && events.isEmpty && hangs.isEmpty then
          .done afterExhausted
        else
          .step .nowMs fun now =>
            (operationalAlertsProg o hosts events hangs now silencePeriodMs).bind fun opCode =>
              .done (combineOperationalExit afterExhausted opCode)

/-- Full `lung-queue blocks` program including exhausted snapshot items and operational alerts. -/
def blocksWith (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts)
    (hosts : List String := []) (events : List TickEvent.TickEvent := [])
    (hangs : List Alerts.HangEvent := []) (silencePeriodMs : Nat := 0) : Prog Nat :=
  (blocks planner file o).bind (afterBlocks o hosts events hangs silencePeriodMs)

/-! ## The order of the fetches and of the sends -/

theorem fetchAll_exec (w : ∀ {β : Type}, Act β → β) (ms : List Nat) (k : List (Option String) → Prog Nat) :
    exec w (fetchAll ms k) = (ms.map Seen.original ++ (exec w (k (ms.map fun m => bodyOf (w (Act.original m))))).1,
      (exec w (k (ms.map fun m => bodyOf (w (Act.original m))))).2) := by
  induction ms generalizing k with
  | nil => simp [fetchAll]
  | cons m ms ih =>
    simp only [fetchAll, exec, ih, Act.seen, List.map_cons, List.cons_append]

theorem sendTrace_ok (w : ∀ {β : Type}, Act β → β) (l : List (String × String)) (h : ∀ n b, ∃ x, w (Act.send n b) = .ok x) :
    sendTrace w l = (l.map fun p => Seen.send p.1 p.2 true, none) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨n, b⟩ := p
    obtain ⟨x, hx⟩ := h n b
    simp [sendTrace, hx, ih]

/-- At the first failed send the trace ends with it, and what came before is the sends that succeeded: a prefix of the list. -/
theorem sendTrace_stops (w : ∀ {β : Type}, Act β → β) (l : List (String × String)) (e : Err) (h : (sendTrace w l).2 = some e) :
    ∃ oks n b, (sendTrace w l).1 = (oks.map fun p => Seen.send p.1 p.2 true) ++ [Seen.send n b false] ∧ oks ++ [(n, b)] <+: l := by
  induction l with
  | nil => simp [sendTrace] at h
  | cons p rest ih =>
    obtain ⟨n, b⟩ := p
    unfold sendTrace at h ⊢
    cases hw : w (Act.send n b) with
    | error e' => exact ⟨[], n, b, by simp, by simp⟩
    | ok x =>
      simp only [hw] at h ⊢
      obtain ⟨oks, n', b', ht, hp⟩ := ih h
      refine ⟨(n, b) :: oks, n', b', ?_, ?_⟩
      · simp [ht]
      · simpa using hp

theorem sendAll_exec (w : ∀ {β : Type}, Act β → β) (l : List (String × String)) (k : Option Err → Prog Nat) :
    exec w (sendAll l k) = ((sendTrace w l).1 ++ (exec w (k (sendTrace w l).2)).1, (exec w (k (sendTrace w l).2)).2) := by
  induction l with
  | nil => simp [sendAll, sendTrace]
  | cons p rest ih =>
    obtain ⟨n, b⟩ := p
    unfold sendAll sendTrace
    cases hw : w (Act.send n b) with
    | error e => simp [exec, hw, Act.seen]
    | ok x => simp [exec, hw, Act.seen, ih]

/-! ## The end of a run: the alert and the cursor -/

/-- The end of a run, unfolded by the alert's answer. -/
theorem report_exec_none (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) (hc : alertOf o (exitR o.requeue d ps) = none) :
    exec w (report file o d ps) = ([Seen.out (renderR o.requeue d ps), Seen.save file d.cursor], exitR o.requeue d ps) := by
  simp [report, hc, exec, Act.seen, settle]

theorem report_exec_some (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) (cmd : String) (hc : alertOf o (exitR o.requeue d ps) = some cmd) :
    exec w (report file o d ps) =
      (match w (Act.alert cmd (renderR o.requeue d ps)) with
       | true => ([Seen.out (renderR o.requeue d ps), Seen.alert cmd (renderR o.requeue d ps) true, Seen.save file d.cursor], exitR o.requeue d ps)
       | false => ([Seen.out (renderR o.requeue d ps), Seen.alert cmd (renderR o.requeue d ps) false], 11)) := by
  cases ha : w (Act.alert cmd (renderR o.requeue d ps)) <;> simp [report, hc, ha, exec, Act.seen, settle]

/-- The cursor is saved exactly when no alert failed. -/
theorem report_saves_iff (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) :
    Seen.save file d.cursor ∈ (exec w (report file o d ps)).1 ↔ ¬ ∃ c t, Seen.alert c t false ∈ (exec w (report file o d ps)).1 := by
  cases hc : alertOf o (exitR o.requeue d ps) with
  | none => simp [report_exec_none w file o d ps hc]
  | some cmd =>
    rw [report_exec_some w file o d ps cmd hc]
    cases ha : w (Act.alert cmd (renderR o.requeue d ps)) <;> simp

theorem report_alert_only_ten (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) (c t : String) (ok : Bool)
    (h : Seen.alert c t ok ∈ (exec w (report file o d ps)).1) : exitR o.requeue d ps = 10 ∧ o.alert = some c := by
  cases hc : alertOf o (exitR o.requeue d ps) with
  | none => simp [report_exec_none w file o d ps hc] at h
  | some cmd =>
    obtain ⟨h1, h2⟩ := alertOf_sound o _ cmd hc
    rw [report_exec_some w file o d ps cmd hc] at h
    cases ha : w (Act.alert cmd (renderR o.requeue d ps)) <;> simp [ha] at h <;> simp [h, h1, h2]

/-- A failed alert exits 11; every other end exits the report's own code. -/
theorem report_failed_alert (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) (cmd : String)
    (hc : alertOf o (exitR o.requeue d ps) = some cmd) (hf : w (Act.alert cmd (renderR o.requeue d ps)) = false) :
    (exec w (report file o d ps)).2 = 11 := by
  rw [report_exec_some w file o d ps cmd hc, hf]

theorem report_exit_kept (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan)
    (h : ∀ cmd, alertOf o (exitR o.requeue d ps) = some cmd → w (Act.alert cmd (renderR o.requeue d ps)) = true) :
    (exec w (report file o d ps)).2 = exitR o.requeue d ps := by
  cases hc : alertOf o (exitR o.requeue d ps) with
  | none => rw [report_exec_none w file o d ps hc]
  | some cmd => rw [report_exec_some w file o d ps cmd hc, h cmd hc]

/-- The report fetches and sends nothing. -/
theorem report_no_fetch_send (w : ∀ {β : Type}, Act β → β) (file : String) (o : BlocksOpts) (d : Digest) (ps : List Plan) :
    ∀ s ∈ (exec w (report file o d ps)).1, (∀ m, s ≠ Seen.original m) ∧ (∀ n b ok, s ≠ Seen.send n b ok) := by
  intro s hs
  cases hc : alertOf o (exitR o.requeue d ps) with
  | none => rw [report_exec_none w file o d ps hc] at hs; simp at hs; rcases hs with rfl | rfl <;> simp
  | some cmd =>
    rw [report_exec_some w file o d ps cmd hc] at hs
    cases ha : w (Act.alert cmd (renderR o.requeue d ps)) <;> simp [ha] at hs <;> rcases hs with rfl | rfl | rfl <;> simp

/-! ## The whole verb -/

theorem blocks_outcomes_error (w : ∀ {β : Type}, Act β → β) (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) (e : Err)
    (h : w Act.outcomes = .error e) : exec w (blocks planner file o) = ([Seen.outcomes, Seen.errLine e.message], e.exit) := by
  simp [blocks, exec, h, Act.seen]

theorem withCursor_refused (w : ∀ {β : Type}, Act β → β) (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) (js : List Json) (saved : Option String)
    (h : startCursor saved js = none) : exec w (withCursor planner file o js saved) = ([Seen.errLine (cursorRefusal file)], exitRefused) := by
  simp [withCursor, h, exec, Act.seen]

/-- Without `--requeue` nothing is fetched and nothing is sent. -/
theorem planned_off_quiet (w : ∀ {β : Type}, Act β → β) (planner : List String → Row → Bool → Plan) (file : String) (o : BlocksOpts) (d : Digest) (h : o.requeue = false) :
    ∀ s ∈ (exec w (planned planner file o d)).1, (∀ m, s ≠ Seen.original m) ∧ (∀ n b ok, s ≠ Seen.send n b ok) := by
  have e1 : wanted o d = [] := wanted_off o d h
  have e2 : ∀ bodies, sendsOf (planner (kindsOf o.kinds)) o d bodies = [] := fun bodies => sendsOf_off _ o d bodies h
  simp only [planned, e1, fetchAll, e2, sendAll]
  exact report_no_fetch_send w file o d _

/-! ## The interpreter's side: the ports, and running a program in any monad -/

/-- The world's side of each act, as functions: what a boundary supplies. The match over the acts is HERE, in the spec; the boundary only fills the fields. -/
structure Ports (m : Type → Type) where
  outcomes : m (Except Err (List String))
  snapshot : m (Except Err (List String))
  readCursor : String → m (Option String)
  original : Nat → m (Except Err String)
  send : String → String → m (Except Err (Option Nat))
  out : String → m Unit
  errLine : String → m Unit
  alert : String → String → m Bool
  save : String → Nat × Nat → m Unit
  nowMs : m Nat

/-- One act performed by the ports. -/
def Act.run {m : Type → Type} (p : Ports m) : {β : Type} → Act β → m β
  | _, .outcomes => p.outcomes
  | _, .snapshot => p.snapshot
  | _, .readCursor f => p.readCursor f
  | _, .original n => p.original n
  | _, .send i b => p.send i b
  | _, .out t => p.out t
  | _, .errLine t => p.errLine t
  | _, .alert c t => p.alert c t
  | _, .save f c => p.save f c
  | _, .nowMs => p.nowMs

/-- A program performed by the ports: each act, then what follows its answer. -/
def Prog.run {m : Type → Type} [Monad m] (p : Ports m) {α : Type} : Prog α → m α
  | .done a => pure a
  | .step a k => do Prog.run p (k (← a.run p))

/-- The ports of an oracle, in the identity monad: the program performed there is `exec`'s value. -/
def Ports.ofOracle (w : ∀ {β : Type}, Act β → β) : Ports Id where
  outcomes := w Act.outcomes
  snapshot := w Act.snapshot
  readCursor f := w (Act.readCursor f)
  original n := w (Act.original n)
  send i b := w (Act.send i b)
  out t := w (Act.out t)
  errLine t := w (Act.errLine t)
  alert c t := w (Act.alert c t)
  save f c := w (Act.save f c)
  nowMs := w Act.nowMs

/-- Performing a program through the ports of an oracle gives the value `exec` computes: the interpreter and the proofs speak of the same program. -/
theorem run_ofOracle (w : ∀ {β : Type}, Act β → β) {α : Type} (pr : Prog α) : Prog.run (Ports.ofOracle w) pr = (exec w pr).2 := by
  induction pr with
  | done a => rfl
  | step a k ih =>
    have e : Act.run (Ports.ofOracle w) a = w a := by cases a <;> rfl
    show Prog.run (Ports.ofOracle w) (k (Act.run (Ports.ofOracle w) a)) = _
    rw [e, ih]; rfl

/-! ## Witnesses -/

/-- An oracle over a small world: an original is unreadable, a send answers by `sendOk`, the alert by `alertOk`, the store by `up` (the answers are typed values; nothing here parses text, the kernel does not reduce `Json.parse`). -/
def world (up alertOk sendOk : Bool) : ∀ {β : Type}, Act β → β
  | _, .outcomes => if up then .ok [] else .error (.unreachable "down")
  | _, .snapshot => if up then .ok [] else .error (.unreachable "down")
  | _, .readCursor _ => some "0 0"
  | _, .original _ => .error (.refused "none")
  | _, .send _ _ => if sendOk then .ok (some 9) else .error (.unreachable "down")
  | _, .out _ => ()
  | _, .errLine _ => ()
  | _, .alert _ _ => alertOk
  | _, .save _ _ => ()
  | _, .nowMs => 0

def optsRq : BlocksOpts := { requeue := true, alert := some "notify" }

/-- Two blocked rows (kind `gate`, not one the operator retries) from a cursor before them: both are left for a person. -/
def sampleRows : List Json := [rowJson 5 "a" "blocked", rowJson 6 "b" "blocked"]

def kept (l : List Seen) : List Seen := l.filter fun s => match s with | .send .. | .original _ | .save .. | .alert .. => true | _ => false

/-- The whole order: both originals fetched in order, no send (no body), the alert, then the cursor saved; exit 10. -/
theorem witness_run : (exec (world true true true) (withCursor plan "cur" optsRq sampleRows (some "0 0"))).2 = 10 ∧
    kept (exec (world true true true) (withCursor plan "cur" optsRq sampleRows (some "0 0"))).1 =
      [.original 5, .original 6, .alert "notify" (renderR true (digest (0, 0) sampleRows) [.leave .notRetryKind, .leave .notRetryKind]) true, .save "cur" (6000000, 6)] := by
  decide +kernel

/-- A failed alert: exit 11 and no save (the witness of `report_failed_alert` and `report_saves_iff`). -/
theorem witness_alert_failed : (exec (world true false true) (withCursor plan "cur" optsRq sampleRows (some "0 0"))).2 = 11 ∧
    ((exec (world true false true) (withCursor plan "cur" optsRq sampleRows (some "0 0"))).1.any fun s => match s with | .save .. => true | _ => false) = false := by
  decide +kernel

/-- An oracle for sends only: the one named `bad` fails. -/
def sendWorld (bad : String) : ∀ {β : Type}, Act β → β
  | _, .outcomes => .ok []
  | _, .snapshot => .ok []
  | _, .readCursor _ => none
  | _, .original _ => .error (.refused "none")
  | _, .send n _ => if n == bad then .error (.unreachable "down") else .ok none
  | _, .out _ => ()
  | _, .errLine _ => ()
  | _, .alert _ _ => true
  | _, .save _ _ => ()
  | _, .nowMs => 0

/-- Sends: three in order; the second fails; the third is never made (the witness of `sendTrace_stops`). -/
theorem witness_send_stops : (sendTrace (sendWorld "b") [("a", "1"), ("b", "2"), ("c", "3")]).1 = [.send "a" "1" true, .send "b" "2" false] ∧
    (sendTrace (sendWorld "z") [("a", "1"), ("b", "2")]).1 = [.send "a" "1" true, .send "b" "2" true] := by
  decide +kernel

/-- The interpreter's run and `exec` agree, concretely: the same exit code (the witness of `run_ofOracle`). -/
theorem witness_run_ofOracle : (Prog.run (Ports.ofOracle (world true true true)) (withCursor plan "cur" optsRq sampleRows (some "0 0")) : Nat) = 10 :=
  (run_ofOracle _ _).trans witness_run.1

/-- The store is down: one line on stderr, exit 3 (the witness of `blocks_outcomes_error`). -/
theorem witness_store_down : exec (world false true true) (blocks plan "cur" {}) = ([.outcomes, .errLine (Err.unreachable "down").message], 3) := by
  decide +kernel

/-- A cursor file that holds no cursor: refused with exit 2, before any fetch (the witness of `withCursor_refused`). -/
theorem witness_cursor_refused : startCursor (some "junk") sampleRows = none ∧ (exec (world true true true) (withCursor plan "cur" {} sampleRows (some "junk"))).2 = 2 := by
  decide +kernel

/-- Without `--requeue` and with no alert: nothing fetched, nothing sent; the cursor is saved (the witness of `planned_off_quiet`). -/
theorem witness_off : kept (exec (world true true true) (withCursor plan "cur" {} sampleRows (some "0 0"))).1 = [.save "cur" (6000000, 6)] := by
  decide +kernel

/-! ## Post-blocks phase: exhausted snapshot items and operational alerts -/

theorem exec_bind (w : ∀ {β : Type}, Act β → β) {α γ : Type} (p : Prog α) (k : α → Prog γ) :
    exec w (p.bind k) = ((exec w p).1 ++ (exec w (k (exec w p).2)).1, (exec w (k (exec w p).2)).2) := by
  induction p with
  | done a => simp [Prog.bind, exec]
  | step act f ih =>
    simp only [Prog.bind, exec, ih (w act), List.cons_append]

theorem outLines_exec (w : ∀ {β : Type}, Act β → β) {α : Type} (ls : List String) (k : Prog α) :
    exec w (outLines ls k) = (ls.map Seen.out ++ (exec w k).1, (exec w k).2) := by
  induction ls with
  | nil => simp [outLines]
  | cons l ls ih => simp [outLines, exec, ih, Act.seen]

theorem alertLine_eq (a : Alerts.Alert) :
    alertLine a = s!"alert: {a.kind.name} host={a.host} at={a.atMs} detail={a.detail}" := rfl

theorem operationalAlertLines_eq (hosts : List String) (events : List TickEvent.TickEvent)
    (hangs : List Alerts.HangEvent) (nowMs silencePeriodMs : Nat) :
    operationalAlertLines hosts events hangs nowMs silencePeriodMs =
      (Alerts.evaluate hosts events hangs nowMs silencePeriodMs).map alertLine := rfl

theorem combineOperationalExit_eleven (afterExhausted : Nat) :
    combineOperationalExit afterExhausted 11 = 11 := rfl

theorem combineOperationalExit_zero (opCode : Nat) :
    combineOperationalExit 0 opCode = opCode := by
  unfold combineOperationalExit
  split <;> simp_all

theorem combineOperationalExit_nonzero (afterExhausted opCode : Nat)
    (ha : afterExhausted ≠ 0) (ho : opCode ≠ 11) :
    combineOperationalExit afterExhausted opCode = afterExhausted := by
  simp [combineOperationalExit, ha, ho]

theorem isFatalBaseExit_iff (code : Nat) :
    isFatalBaseExit code = true ↔ code = 2 ∨ code = 3 ∨ code = 11 := by
  simp [isFatalBaseExit, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- A fatal base exit (2, 3, or 11) skips snapshot, exhausted output, and operational alerts. -/
theorem afterBlocks_fatal (w : ∀ {β : Type}, Act β → β) (o : BlocksOpts) (hosts : List String)
    (events : List TickEvent.TickEvent) (hangs : List Alerts.HangEvent) (silencePeriodMs baseCode : Nat)
    (hf : isFatalBaseExit baseCode = true) :
    exec w (afterBlocks o hosts events hangs silencePeriodMs baseCode) = ([], baseCode) := by
  simp [afterBlocks, hf, exec]

/-- Without telemetry inputs and with no exhausted snapshot rows, `afterBlocks` checks `snapshot` once and keeps `baseCode`. -/
theorem afterBlocks_quiet_no_telemetry (w : ∀ {β : Type}, Act β → β) (o : BlocksOpts)
    (silencePeriodMs baseCode : Nat) (hf : isFatalBaseExit baseCode = false)
    (hs : w Act.snapshot = .ok []) :
    exec w (afterBlocks o [] [] [] silencePeriodMs baseCode) = ([Seen.snapshot], baseCode) := by
  simp [afterBlocks, hf, exec, Act.seen, hs, exhaustedRows, exitWithExhausted, outLines]

/-- When no operational alerts fire, `operationalAlertsProg` emits nothing, calls no alert command, and exits 0. -/
theorem operationalAlertsProg_quiet (w : ∀ {β : Type}, Act β → β) (o : BlocksOpts) (hosts : List String)
    (events : List TickEvent.TickEvent) (hangs : List Alerts.HangEvent) (nowMs silencePeriodMs : Nat)
    (hq : operationalAlertLines hosts events hangs nowMs silencePeriodMs = []) :
    exec w (operationalAlertsProg o hosts events hangs nowMs silencePeriodMs) = ([], 0) := by
  simp [operationalAlertsProg, hq, exec]

/-- When operational alerts fire and `--alert` fails, `operationalAlertsProg` exits 11. -/
theorem operationalAlertsProg_alert_failed (w : ∀ {β : Type}, Act β → β) (o : BlocksOpts) (hosts : List String)
    (events : List TickEvent.TickEvent) (hangs : List Alerts.HangEvent) (nowMs silencePeriodMs : Nat)
    (cmd : String) (hne : operationalAlertLines hosts events hangs nowMs silencePeriodMs ≠ [])
    (ha : o.alert = some cmd)
    (hf : w (Act.alert cmd (String.intercalate "\n" (operationalAlertLines hosts events hangs nowMs silencePeriodMs))) = false) :
    (exec w (operationalAlertsProg o hosts events hangs nowMs silencePeriodMs)).2 = 11 := by
  have hempty : (operationalAlertLines hosts events hangs nowMs silencePeriodMs).isEmpty = false := by
    cases h : operationalAlertLines hosts events hangs nowMs silencePeriodMs with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp [operationalAlertsProg, hempty, outLines_exec, ha, exec, hf]

/-- A failing store ends `blocksWith` immediately without running `snapshot` or `nowMs`. -/
theorem blocksWith_outcomes_error (w : ∀ {β : Type}, Act β → β) (planner : List String → Row → Bool → Plan)
    (file : String) (o : BlocksOpts) (hosts : List String) (events : List TickEvent.TickEvent)
    (hangs : List Alerts.HangEvent) (silencePeriodMs : Nat) (e : Err)
    (hw : w Act.outcomes = .error e) (hf : isFatalBaseExit e.exit = true) :
    exec w (blocksWith planner file o hosts events hangs silencePeriodMs) = ([Seen.outcomes, Seen.errLine e.message], e.exit) := by
  simp [blocksWith, exec_bind, blocks_outcomes_error w planner file o e hw, afterBlocks_fatal w o hosts events hangs silencePeriodMs e.exit hf]

/-- Witness: fatal base exit skips `afterBlocks`. -/
theorem witness_afterBlocks_fatal :
    exec (world true true true) (afterBlocks {} [] [] [] 0 11) = ([], 11) := by
  decide +kernel

/-- Witness: quiet `afterBlocks` with no telemetry reads `snapshot` and preserves exit 0. -/
theorem witness_afterBlocks_quiet :
    exec (world true true true) (afterBlocks {} [] [] [] 0 0) = ([.snapshot], 0) := by
  decide +kernel

/-- Witness: operational alert fires and fails -> exit 11, after emitting the alert line. -/
theorem witness_operationalAlerts_failed :
    exec (world true false true) (operationalAlertsProg optsRq ["h1"] [] [] 1000 500) =
      ([.out "alert: silentHost host=h1 at=1000 detail=0",
        .alert "notify" "alert: silentHost host=h1 at=1000 detail=0" false], 11) := by
  decide +kernel

/-- Witness: `blocksWith` on unreachable store exits 3 without calling `snapshot` or `nowMs`. -/
theorem witness_blocksWith_down :
    exec (world false true true) (blocksWith plan "cur" {}) = ([.outcomes, .errLine (Err.unreachable "down").message], 3) := by
  decide +kernel

/-- Witness: `combineOperationalExit` non-vacuity for 11, 0, and non-zero. -/
theorem witness_combineOperationalExit :
    combineOperationalExit 10 11 = 11 ∧
    combineOperationalExit 0 10 = 10 ∧
    combineOperationalExit 10 0 = 10 := by
  decide +kernel

end BlocksProgram
end LungSpec
