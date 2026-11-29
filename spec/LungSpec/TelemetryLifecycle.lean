import LeanJson.Compat
import VbmDispatcher
import LungSpec.TelemetryEvent
import LungSpec.JournalEvents
import LungSpec.JournalDrive
import LungSpec.WorkSteps
/-! # LungSpec.TelemetryLifecycle: which telemetry event a run's transition emits, and what a host's spool writes (decision 0070 V1, V2, V8, V9; 0054 principles 4 and 6; behind the host profile key `telemetry`)

`Lung.TelemetrySpool` is a BOUNDARY: it appends the text this module gives it to a file and decides nothing. `lung-work` and `lung-serve` name a transition (a `Mark`) and call it. Everything else is here, as total functions of typed data:
* **Whether the spool is on, where, for whom** (`Cfg.ofProfile`): absent or `false` is OFF, never a default directory and never a default tenant; the run's file (`Cfg.file`); the instance's name (`instanceName`); the image and commit from the build (`pick`, never a constant).
* **Which event a transition emits** (`Mark.items`: the worker's claim-side marks, the supervisor's `RunEvent`s as telemetry kinds, the end of an orchestration, the journal's projection). Off emits nothing (`emitted_off`).
* **The numbering and the text** (`stamp`, `Batch.text`): `seq` continues from the file's own line count, so the supervisor and the worker of one run share one gapless numbering.
* **The counted loss** (`Acct`): a batch that could not be written is counted, and the next batch that can be written is preceded by ONE `loss` event with that count (`SinkLaws`: counted loss, no silent drop). `Acct.settle` is the account after an attempt.
* **The file as a whole** (`Life.emit`, a model of the spool's file under any sequence of attempts that succeed or fail): `seq_emit` (gapless from 1), `emit_fail` (a failed write leaves the file as it was and counts the batch), `emit_loss_leads` (the next success writes the loss first).
Proved: `ofProfile_absent`, `ofProfile_false`, `file_ok`; `seq_stamp`, `stamp_ok`, `stamp_roundtrip`; `after_conserves`, `after_fail_counts`, `after_ok_clears`, `items_loss`, `items_noloss`, `settle_empty` (an empty batch changes no account: a pending loss is never cleared by writing nothing);
`runKind_none_iff`; `Mark.items_length`; `emitted_off`; `stamp_project`; `seq_emit`, `emit_fail`, `emit_ok`, `emit_loss_leads`, `emit_conserves`.
Not proved: that the file's lines are written whole and its line count read under the file's lock (the boundary's contract); that an event's line holds no newline (`Json.compress` escapes it, the toolchain's); that a `RunEvent` of the supervisor is the only account of why a worker went (`workerGone` carries no reason: it is the explicit `unknown`).

incubating: none (specific to lung's telemetry). -/
open LeanJson.Compat LungSpec.TelemetryEvent

namespace LungSpec.TelemetryLifecycle

/-! ## Whether the spool is on, and where -/

/-- Where, and for whom, a host writes its spool: both are the operator's data. -/
structure Cfg where
  dir : String
  tenant : String
  deriving DecidableEq, Repr

/-- The spool's setting from a host profile: the object `telemetry` with a non-empty `spool_dir` and `tenant`. Absent, `false` or anything else is OFF (`none`). -/
def Cfg.ofProfile (p : Json) : Option Cfg :=
  match p.getObjVal? "telemetry" with
  | .ok (Json.obj t) =>
    match (Json.obj t).getObjVal? "spool_dir", (Json.obj t).getObjVal? "tenant" with
    | .ok (Json.str d), .ok (Json.str n) => if d.isEmpty || n.isEmpty then none else some ⟨d, n⟩
    | _, _ => none
  | _ => none

/-- The file of a run: `<spool_dir>/<run>.jsonl`, for a run name that is one path component. -/
def Cfg.file (c : Cfg) (run : String) : Option String :=
  if run.isEmpty || run.contains '/' then none else some (c.dir ++ "/" ++ run ++ ".jsonl")

theorem ofProfile_absent : Cfg.ofProfile (Json.mkObj []) = none := rfl
theorem ofProfile_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.bool false)]) = none := rfl
/-- Non-vacuity: a profile that names both keys turns it on; an empty tenant does not. -/
example : Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("spool_dir", Json.str "/s"), ("tenant", Json.str "t0")])]) = some ⟨"/s", "t0"⟩ := rfl
example : Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("spool_dir", Json.str "/s"), ("tenant", Json.str "")])]) = none := rfl

theorem file_ok (c : Cfg) (run : String) (f : String) (h : c.file run = some f) : f = c.dir ++ "/" ++ run ++ ".jsonl" := by
  unfold Cfg.file at h; split at h <;> simp_all
example : (Cfg.file ⟨"/s", "t0"⟩ "item-1") = some "/s/item-1.jsonl" := by simp [Cfg.file]
example : (Cfg.file ⟨"/s", "t0"⟩ "a/b") = none := by simp [Cfg.file]

/-- The first of the candidate readings (the build's environment, then the checkout the binary was built from) that is a non-empty string; the explicit empty string when there is none. Never a constant. -/
def pick (xs : List (Option String)) : String :=
  match xs.filterMap id |>.find? (fun s => !s.isEmpty) with
  | some s => s
  | none => ""

theorem pick_nil : pick [] = "" := rfl
theorem pick_first (a : String) (r : List (Option String)) (h : a.isEmpty = false) : pick (some a :: r) = a := by simp [pick, h]
theorem pick_skip (r : List (Option String)) : pick (none :: r) = pick r := rfl
theorem pick_empty_skipped (r : List (Option String)) : pick (some "" :: r) = pick r := by simp [pick]
example : pick [none, some "", some "c0"] = "c0" := by decide
example : pick [none, none] = "" := by decide

/-- The environment variables the build sets: the digest the instance was started from, and the lung commit. -/
def imageVar : String := "LUNG_IMAGE"
def commitVar : String := "LUNG_COMMIT"

/-- The checkout the host profile names for lung (`repos.lung`), when it names one: the fallback reading of the commit. -/
def commitDir (prof : Json) : Option String :=
  let d := WorkSteps.repoPath prof "lung"
  if d.isEmpty then none else some d

/-- The arguments of the one `git` call that reads a checkout's commit. -/
def commitArgs (dir : String) : Array String := #["-C", dir, "rev-parse", "HEAD"]

/-- The commit the git call printed: only when it exited zero. -/
def commitOf (code : Nat) (out : String) : Option String := if code = 0 then some out.trimAscii.toString else none

theorem commitOf_zero (out : String) : commitOf 0 out = some out.trimAscii.toString := rfl
theorem commitOf_fail (c : Nat) (out : String) (h : c ≠ 0) : commitOf c out = none := by simp [commitOf, h]
example : commitOf 1 "abc" = none := commitOf_fail 1 _ (by decide)

/-- The instance's name: the host's id, the process's role (`worker`, `supervisor`) and its pid. -/
def instanceName (me role : String) (pid : Nat) : String := s!"{me}-{role}-{pid}"

example : instanceName "h0" "worker" 7 = "h0-worker-7" := rfl

/-! ## Numbering and text -/

/-- The envelope's constant part: who emits. -/
structure Who where
  tenant : String
  run : String
  item : String
  «instance» : String
  image : String
  commit : String

/-- The envelope of a spool: the tenant is the profile's, the run and item the item's id, image and commit the build's. -/
def Who.of (c : Cfg) (id me role : String) (pid : Nat) (image commit : String) : Who := ⟨c.tenant, id, id, instanceName me role pid, image, commit⟩

/-- The events of a batch of (time, kind), numbered from `n`. -/
def stamp (w : Who) : Nat → List (Nat × Kind) → List TelemetryEvent.Event
  | _, [] => []
  | n, (t, k) :: r => ⟨⟨currentVersion, w.tenant, w.run, w.item, w.«instance», w.image, w.commit, n, t⟩, k⟩ :: stamp w (n + 1) r

theorem seq_stamp (w : Who) (xs : List (Nat × Kind)) (n : Nat) : (stamp w n xs).map (·.env.seq) = List.range' n xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x r ih => obtain ⟨t, k⟩ := x; simp [stamp, ih, List.range'_succ]

theorem length_stamp (w : Who) (xs : List (Nat × Kind)) (n : Nat) : (stamp w n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x r ih => obtain ⟨t, k⟩ := x; simp [stamp, ih]

theorem stamp_ok (w : Who) (hw : w.tenant.isEmpty = false) (xs : List (Nat × Kind)) (hx : ∀ x ∈ xs, x.2.costOk = true) (n : Nat) (hn : 1 ≤ n) :
    ∀ e ∈ stamp w n xs, e.ok = true := by
  induction xs generalizing n with
  | nil => simp [stamp]
  | cons x r ih =>
    obtain ⟨t, k⟩ := x
    intro e he
    simp only [stamp, List.mem_cons] at he
    rcases he with rfl | he
    · have := hx (t, k) (by simp)
      simp [Event.ok, currentVersion, hw, this]; omega
    · exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (n + 1) (by omega) e he

theorem stamp_roundtrip (w : Who) (hw : w.tenant.isEmpty = false) (xs : List (Nat × Kind)) (hx : ∀ x ∈ xs, x.2.costOk = true) (n : Nat) (hn : 1 ≤ n) :
    ∀ e ∈ stamp w n xs, decode (encode e) = .ok e := fun e he => decode_encode e (stamp_ok w hw xs hx n hn e he)

/-- Non-vacuity: the numbering starts where it is told and counts up. -/
example : ((stamp ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 3 [(10, .leaseBeat), (20, .leaseLapsed)]).map (·.env.seq)) = [3, 4] := by decide

/-- **The text a batch appends**: each event's line and a newline, numbered from `n`. -/
def Batch.text (w : Who) (n : Nat) (xs : List (Nat × Kind)) : String := String.join ((stamp w n xs).map fun e => e.line ++ "\n")

/-- The number of lines of a file's text (its newlines): `seq` of the next event is this plus one. -/
def lineCount (s : String) : Nat := (s.toList.filter (· == '\n')).length

example : lineCount "" = 0 := by simp [lineCount]
example : lineCount "a\nb\n" = 2 := by simp [lineCount]
example : Batch.text ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 1 [] = "" := rfl

/-! ## The counted loss -/

/-- The spool's account: events written, events counted by a loss event that was written, events lost and not yet counted. -/
structure Acct where
  lost : Nat
  data : Nat
  sunk : Nat
  deriving DecidableEq, Repr

def Acct.offered (a : Acct) : Nat := a.data + a.sunk + a.lost

/-- The one name a spool's own loss carries. -/
def lossKind : String := "spool:write"

/-- The loss event that leads the next batch: only when something is pending. -/
def Acct.pending (a : Acct) : Option Kind := if a.lost = 0 then none else some (.loss a.lost lossKind)

/-- What is written for a batch: the pending loss (at the first event's time), then the batch. A batch of nothing writes nothing. -/
def Acct.items (a : Acct) (xs : List (Nat × Kind)) : List (Nat × Kind) :=
  match a.pending, xs with
  | some k, (t, x) :: r => (t, k) :: (t, x) :: r
  | _, _ => xs

/-- The account after a batch of `n` events was written (`ok`) or not. A failure counts the batch; a success writes the pending loss with it and clears it. -/
def Acct.after (a : Acct) (n : Nat) (ok : Bool) : Acct :=
  if ok then ⟨0, a.data + n, a.sunk + a.lost⟩ else { a with lost := a.lost + n }

theorem after_conserves (a : Acct) (n : Nat) (ok : Bool) : (a.after n ok).offered = a.offered + n := by
  cases ok <;> simp [Acct.after, Acct.offered] <;> omega

/-- **Counted, never silent**: a batch that could not be written adds exactly its size to what is pending. -/
theorem after_fail_counts (a : Acct) (n : Nat) : (a.after n false).lost = a.lost + n := rfl

/-- A written batch carries the pending loss and clears it. -/
theorem after_ok_clears (a : Acct) (n : Nat) : (a.after n true).lost = 0 := rfl

theorem items_noloss (a : Acct) (xs : List (Nat × Kind)) (h : a.lost = 0) : a.items xs = xs := by
  unfold Acct.items Acct.pending; simp [h]

/-- **The loss event leads the batch, once, with the pending count.** -/
theorem items_loss (a : Acct) (t : Nat) (x : Kind) (r : List (Nat × Kind)) (h : a.lost ≠ 0) :
    a.items ((t, x) :: r) = (t, .loss a.lost lossKind) :: (t, x) :: r := by
  unfold Acct.items Acct.pending; simp [h]

/-- What is written for a batch, or nothing at all when the batch is empty (no file is made for nothing). -/
def Acct.plan (a : Acct) (xs : List (Nat × Kind)) : Option (List (Nat × Kind)) := if xs.isEmpty then none else some (a.items xs)

theorem plan_none_iff (a : Acct) (xs : List (Nat × Kind)) : a.plan xs = none ↔ xs = [] := by
  unfold Acct.plan; split <;> simp_all

/-- The account after an attempt to write the batch `xs` (`ok`: it was written). An empty batch writes nothing, so it changes nothing: a pending loss is never cleared by an attempt that did not write it. -/
def Acct.settle (a : Acct) (xs : List (Nat × Kind)) (ok : Bool) : Acct := if xs.isEmpty then a else a.after xs.length ok

theorem settle_empty (a : Acct) (ok : Bool) : a.settle [] ok = a := rfl
theorem settle_fail (a : Acct) (xs : List (Nat × Kind)) (h : xs ≠ []) : (a.settle xs false).lost = a.lost + xs.length := by
  unfold Acct.settle; cases xs with
  | nil => exact absurd rfl h
  | cons x r => rfl

/-- Non-vacuity: a spool that lost two events writes a `loss 2` before the next batch, and not before the one after. -/
example : Acct.plan ⟨2, 5, 0⟩ [] = none := rfl
example : (Acct.items ⟨2, 5, 0⟩ [(7, .leaseBeat)]) = [(7, .loss 2 lossKind), (7, .leaseBeat)] := by decide
example : (Acct.after ⟨2, 5, 0⟩ 1 true) = ⟨0, 6, 2⟩ := by decide
example : (Acct.settle ⟨2, 5, 0⟩ [(7, .leaseBeat)] false).lost = 3 := by decide
example : (Acct.settle ⟨2, 5, 0⟩ [] true).lost = 2 := by decide

/-! ## The file under any run of attempts -/

/-- The spool's file as its events, and the account: the whole state of one process's spool. -/
structure Life where
  file : List TelemetryEvent.Event := []
  acct : Acct := ⟨0, 0, 0⟩

/-- One attempt to append the batch `xs` (`ok`: the write went through): the file gains the batch (with the pending loss first), numbered from its own length, and the account settles. -/
def Life.emit (w : Who) (l : Life) (xs : List (Nat × Kind)) (ok : Bool) : Life :=
  match l.acct.plan xs with
  | some ys => if ok then { file := l.file ++ stamp w (l.file.length + 1) ys, acct := l.acct.settle xs true } else { l with acct := l.acct.settle xs false }
  | none => l

/-- A file is numbered 1..n. -/
def Life.gapless (l : Life) : Prop := l.file.map (·.env.seq) = List.range' 1 l.file.length

theorem Life.emit_gapless (w : Who) (l : Life) (xs : List (Nat × Kind)) (ok : Bool) (h : l.gapless) : (l.emit w xs ok).gapless := by
  unfold Life.emit
  cases hp : l.acct.plan xs with
  | none => simpa [hp] using h
  | some ys =>
    by_cases hok : ok
    · simp only [hok, ite_true, Life.gapless, List.map_append, seq_stamp, List.length_append, length_stamp]
      unfold Life.gapless at h
      rw [h]
      have := @List.range'_append 1 l.file.length ys.length 1
      rw [Nat.one_mul, Nat.add_comm 1] at this
      exact this
    · simpa [hok, Life.gapless] using h

/-- **A failed write leaves the file as it was and counts the batch.** -/
theorem Life.emit_fail (w : Who) (l : Life) (xs : List (Nat × Kind)) (h : xs ≠ []) : (l.emit w xs false).file = l.file ∧ (l.emit w xs false).acct.lost = l.acct.lost + xs.length := by
  have hp : l.acct.plan xs = some (l.acct.items xs) := by unfold Acct.plan; cases xs <;> simp_all
  simp only [Life.emit, hp, Bool.false_eq_true, ite_false]
  exact ⟨trivial, settle_fail _ _ h⟩

/-- **A successful write clears the loss, and the file gains the batch with the pending loss ahead of it.** -/
theorem Life.emit_loss_leads (w : Who) (l : Life) (t : Nat) (x : Kind) (r : List (Nat × Kind)) (h : l.acct.lost ≠ 0) :
    (l.emit w ((t, x) :: r) true).file = l.file ++ stamp w (l.file.length + 1) ((t, .loss l.acct.lost lossKind) :: (t, x) :: r) ∧ (l.emit w ((t, x) :: r) true).acct.lost = 0 := by
  simp [Life.emit, Acct.plan, items_loss _ _ _ _ h, Acct.settle, Acct.after]

/-- Non-vacuity: a failed write, then a write: the file holds the loss (counting the failed one) and then the batch, numbered 1, 2. -/
example : let w : Who := ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩
    let l := (Life.emit w (Life.emit w {} [(1, .leaseBeat)] false) [(2, .leaseLapsed)] true)
    l.file.map (fun e => (e.env.seq, e.kind)) = [(1, .loss 1 lossKind), (2, .leaseLapsed)] := by decide

/-! ## What a transition emits -/

/-- A process's exit status as the reason of an infrastructure failure: the timeout's own status is `timedOut`, any other is carried. -/
def reasonOfExit (code : Nat) : InfraReason := if code = 124 then .timedOut else .exited code

example : reasonOfExit 124 = .timedOut := rfl
example : reasonOfExit 3 = .exited 3 := rfl

/-- A supervisor `RunEvent` as a telemetry kind. `beat` is the timer (the renewal it asks for, `renewed`, is the lease's beat), the worker's report is emitted by the worker, `finished` and `cleaned` are no state of the run: these four have none. -/
def runKind : VbmDispatcher.RunEvent → Option Kind
  | .beat => none
  | .renewed => some .leaseBeat
  | .renewRefused => some .leaseLapsed
  | .renewUnreachable => some (.infraFailure .unknown)
  | .workerReported _ => none
  | .workerGone => some (.infraFailure .unknown)
  | .workerStopped => some (.infraFailure .evicted)
  | .finished => none
  | .finishRefused => some .leaseLapsed
  | .finishUnreachable => some (.infraFailure .unknown)
  | .cleaned => none
  | .deadline => some (.infraFailure .timedOut)

theorem runKind_none_iff (e : VbmDispatcher.RunEvent) :
    runKind e = none ↔ (e = .beat ∨ (∃ r, e = .workerReported r) ∨ e = .finished ∨ e = .cleaned) := by
  cases e <;> simp [runKind]

example : runKind .renewRefused = some .leaseLapsed := rfl
example : runKind .deadline = some (.infraFailure .timedOut) := rfl

/-- A string member of an object. -/
def strOf (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (Json.str s) => some s
  | _ => none

/-- The events of a worker's end that the journal does not carry: a non-zero exit of the orchestrator is an infrastructure failure with its reason, and a `landed` sha in its typed report is a landing. The block and the rounds' ends are the journal's (`JournalEvents.project`), never repeated here. Nothing is read from prose. -/
def endKinds (report : Option Json) (code : Nat) : List Kind :=
  (if code = 0 then [] else [.infraFailure (reasonOfExit code)]) ++
  match report.bind (strOf · "landed") with
  | some sha => [.landed sha]
  | none => []

theorem endKinds_exit (r : Option Json) (c : Nat) (h : c ≠ 0) : (endKinds r c).head? = some (.infraFailure (reasonOfExit c)) := by
  simp [endKinds, h]

theorem endKinds_length (r : Option Json) (c : Nat) : (endKinds r c).length ≤ 2 := by
  unfold endKinds; split <;> split <;> simp_all

theorem endKinds_costOk (r : Option Json) (c : Nat) : ∀ k ∈ endKinds r c, k.costOk = true := by
  intro k hk
  unfold endKinds at hk
  simp only [List.mem_append] at hk
  rcases hk with hk | hk
  · split at hk <;> simp_all [Kind.costOk]
  · split at hk <;> simp_all [Kind.costOk]

/-- Non-vacuity: a clean exit and a landed report is one `landed`; a killed one with no report is the exit's reason; a clean one with no report says nothing. -/
example : endKinds (some (Json.mkObj [("landed", Json.str "abc")])) 0 = [.landed "abc"] := by
  simp [endKinds, strOf, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]
example : endKinds none 124 = [.infraFailure .timedOut] := by simp [endKinds, reasonOfExit]
example : endKinds none 0 = [] := rfl

/-! ## The journal's projection, numbered into the spool -/

/-- Lung's journal format: the library's JSON-lines parameters, the chain starting from the label's hash (`Lung.Jnl.params` is this). -/
def journalParams : VbmJournal.Params := VbmJournal.Params.jsonl "lung-journal-v1".toUTF8.toList

/-- The entries of a journal file's bytes: the chain verified (fail closed) and every record decoded as lung's, else `none`. No signature is read: the projection is telemetry, the journal stays the evidence. -/
def entriesOfBytes (b : ByteArray) : Option (List Entry) :=
  (VbmJournal.readB journalParams b).bind fun r => (JournalDrive.decodeFrom 1 r.entries).toOption

/-- The envelope's constant part of a journal projection's context. -/
def whoOf (c : JournalEvents.Ctx) : Who := ⟨c.tenant, c.run, c.item, c.«instance», c.image, c.commit⟩

/-- The (time, kind) of each projected event. -/
def pairsOf (evs : List TelemetryEvent.Event) : List (Nat × Kind) := evs.map fun e => (e.env.«at», e.kind)

theorem stamp_go (c : JournalEvents.Ctx) : ∀ (xs : List JournalEvents.Seen) (n : Nat) (s : JournalEvents.St),
    stamp (whoOf c) n (pairsOf (JournalEvents.go c n s xs)) = JournalEvents.go c n s xs
  | [], n, s => rfl
  | x :: xs, n, s => by
    have ih := stamp_go c xs (n + 1) (JournalEvents.step c s x).2
    simp only [JournalEvents.go, pairsOf, List.map_cons, stamp, JournalEvents.mk, whoOf, currentVersion] at ih ⊢
    rw [ih]

/-- **Numbering a projection from 1 gives the projection back**: the spool adds no change to what `JournalEvents.project` says (the same events, the same `seq`), so every theorem of the projection holds of the spooled lines. -/
theorem stamp_project (c : JournalEvents.Ctx) (es : List Entry) : stamp (whoOf c) 1 (pairsOf (JournalEvents.project c es)) = JournalEvents.project c es :=
  stamp_go c _ 1 _

example : stamp (whoOf JournalEvents.ctx0) 1 (pairsOf (JournalEvents.project JournalEvents.ctx0 JournalEvents.journal0)) = JournalEvents.project JournalEvents.ctx0 JournalEvents.journal0 := stamp_project _ _

/-- The projection's context from the spool's envelope part, the run's model and its start. -/
def ctxOf (w : Who) (model : String) (start : Nat) : JournalEvents.Ctx := ⟨w.tenant, w.run, w.item, w.«instance», w.image, w.commit, model, start⟩

theorem ctxOf_whoOf (w : Who) (m : String) (t : Nat) : whoOf (ctxOf w m t) = w := by cases w; rfl

/-- The (time, kind) pairs a journal gives the spool: its projection when it could be read, else ONE counted loss (an unreadable journal is never silent). -/
def journalPairs (c : JournalEvents.Ctx) (es : Option (List Entry)) : List (Nat × Kind) :=
  match es with
  | some l => pairsOf (JournalEvents.project c l)
  | none => [(c.start, .loss 1 "journal:unreadable")]

theorem journalPairs_none (c : JournalEvents.Ctx) : journalPairs c none = [(c.start, .loss 1 "journal:unreadable")] := rfl
theorem journalPairs_some (c : JournalEvents.Ctx) (l : List Entry) : (journalPairs c (some l)).length = l.length := by
  simp [journalPairs, pairsOf, JournalEvents.length_project]

/-! ## The transitions -/

/-- A transition of a run that the harness reports: the worker's (the setup's ends, the gate steps, the first round, the end of the orchestration and the journal it left) and the supervisor's (the claim, each event of its run machine). -/
inductive Mark where
  /-- The supervisor won the claim, with the lease it holds. -/
  | claimed (lease : Nat)
  /-- The worker is ready, `ms` milliseconds after it started. -/
  | prepared (ms : Nat)
  /-- A gate step of the worker (`prep`, `prebuild`): its name, milliseconds and exit status. -/
  | gate (name : String) (ms code : Nat)
  /-- The orchestration's first round starts. -/
  | started
  /-- The pool ended the item with a word of its own (a block of that kind). -/
  | poolEnd (kind : String)
  /-- An event the supervisor's run machine took. -/
  | supervisor (e : VbmDispatcher.RunEvent)
  /-- The orchestrator ended with this exit status and typed report. -/
  | orchestrated (report : Option Json) (code : Nat)
  /-- The journal file of the run, for the run's model since `start`: `none` when there is none, `some none` when it could not be read, else its bytes. -/
  | journal (model : String) (start : Nat) (file : Option (Option ByteArray))

/-- **The events a transition emits** (time, kind), at `now`; the numbering is the spool's (`stamp`). -/
def Mark.items (w : Who) (now : Nat) : Mark → List (Nat × Kind)
  | .claimed l => [(now, .claimed l)]
  | .prepared ms => [(now, .prepared (ms / 1000))]
  | .gate nm ms code => [(now, .gateStep nm ms (Int.ofNat code) "")]
  | .started => [(now, .roundStarted 1)]
  | .poolEnd k => [(now, .blocked k)]
  | .supervisor e => ((runKind e).map fun k => (now, k)).toList
  | .orchestrated r c => (endKinds r c).map fun k => (now, k)
  | .journal _ _ none => []
  | .journal model start (some f) => journalPairs (ctxOf w model start) (f.bind entriesOfBytes)

/-- **What a process emits**: nothing when the spool is off (`none`), else the transition's events. -/
def Mark.emitted (cfg : Option Cfg) (w : Who) (now : Nat) (m : Mark) : List (Nat × Kind) :=
  match cfg with
  | none => []
  | some _ => m.items w now

/-- **Off emits nothing**, whatever happens. -/
theorem emitted_off (w : Who) (now : Nat) (m : Mark) : m.emitted none w now = [] := rfl

/-- The marks whose events the journal's projection does not make. -/
def Mark.own : Mark → Bool
  | .journal .. => false
  | _ => true

/-- **One event per transition** (the claim, the worker's marks: exactly one; the orchestration's end: at most two, the reason and the landing; the supervisor's events: at most one). -/
theorem Mark.items_length (w : Who) (now : Nat) (m : Mark) (h : m.own = true) : (m.items w now).length ≤ 2 := by
  cases m with
  | supervisor e => cases hk : runKind e <;> simp [Mark.items, hk]
  | orchestrated r c => simpa [Mark.items] using endKinds_length r c
  | journal model start f => simp [Mark.own] at h
  | _ => simp [Mark.items]

theorem Mark.supervisor_length (w : Who) (now : Nat) (e : VbmDispatcher.RunEvent) : ((Mark.supervisor e).items w now).length ≤ 1 := by
  cases hk : runKind e <;> simp [Mark.items, hk]

/-- **A journal that is not there says nothing; one that cannot be read, or fails its chain, is ONE counted loss; one that reads is one event per record.** -/
theorem Mark.journal_absent (w : Who) (now : Nat) (m : String) (s : Nat) : (Mark.journal m s none).items w now = [] := rfl
theorem Mark.journal_unreadable (w : Who) (now : Nat) (m : String) (s : Nat) : (Mark.journal m s (some none)).items w now = [(s, .loss 1 "journal:unreadable")] := rfl
theorem Mark.journal_length (w : Who) (now : Nat) (m : String) (s : Nat) (b : ByteArray) (l : List Entry) (h : entriesOfBytes b = some l) :
    ((Mark.journal m s (some (some b))).items w now).length = l.length := by
  simp [Mark.items, h, journalPairs, pairsOf, JournalEvents.length_project]

theorem Mark.items_cost_ok (w : Who) (now : Nat) (m : Mark) (h : m.own = true) : ∀ x ∈ m.items w now, x.2.costOk = true := by
  intro x hx
  cases m with
  | claimed l => simp [Mark.items] at hx; subst hx; rfl
  | prepared ms => simp [Mark.items] at hx; subst hx; rfl
  | gate nm ms c => simp [Mark.items] at hx; subst hx; rfl
  | started => simp [Mark.items] at hx; subst hx; rfl
  | poolEnd k => simp [Mark.items] at hx; subst hx; rfl
  | supervisor e => cases hk : runKind e <;> simp [Mark.items, hk] at hx <;> (subst hx; cases e <;> simp [runKind] at hk <;> subst hk <;> rfl)
  | orchestrated r c => simp only [Mark.items, List.mem_map] at hx; obtain ⟨k, hk, rfl⟩ := hx; exact endKinds_costOk r c k hk
  | journal model start f => simp [Mark.own] at h

/-- **Off emits nothing**: a profile that does not turn the spool on has no `Cfg`, and nothing is emitted for any transition. -/
theorem emitted_ofProfile_off (p : Json) (h : Cfg.ofProfile p = none) (w : Who) (now : Nat) (m : Mark) : m.emitted (Cfg.ofProfile p) w now = [] := by
  simp [Mark.emitted, h]

/-- The transitions, as functions: the drivers call these and build no constructor (`WorkEnd.stepProject` does the same for the steps). -/
def mClaimed (lease : Nat) : Mark := .claimed lease
def mPrepared (ms : Nat) : Mark := .prepared ms
def mGate (name : String) (ms code : Nat) : Mark := .gate name ms code
def mStarted : Mark := .started
def mPoolEnd (kind : String) : Mark := .poolEnd kind
def mRun (e : VbmDispatcher.RunEvent) : Mark := .supervisor e
def mEnd (report : Option Json) (code : Nat) : Mark := .orchestrated report code
def mJournal (model : String) (start : Nat) (file : Option (Option ByteArray)) : Mark := .journal model start file

example : (Mark.prepared 4500).items ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 9 = [(9, .prepared 4)] := rfl
example : (Mark.gate "prep" 12 0).items ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 9 = [(9, .gateStep "prep" 12 0 "")] := rfl
example : (Mark.supervisor .beat).items ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 9 = [] := rfl
example : (Mark.supervisor .deadline).items ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 9 = [(9, .infraFailure .timedOut)] := rfl
example : (Mark.emitted (some ⟨"/s", "t0"⟩) ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ 9 .started) = [(9, .roundStarted 1)] := rfl

end LungSpec.TelemetryLifecycle
