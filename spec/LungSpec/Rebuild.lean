import LungSpec.Codec
import LungSpec.InboxIntake
/-! # Rebuilding a run from its journal, and reading the inbox (decision 0007: the deciding code moved into the spec)

Two decisions were handler code in `Interp.lean`:

* **`rebuild`**: what a journal holds (the limits of its header, the out-of-line store, the recorded events, the inbox ids already admitted),
  and when it is refused. `Lung.Interp.rebuild` only parses the header's text into the driver's `Limits` and calls this.
* **the inbox kind**: an item whose id starts with `stop-` asks the agent to stop (the instance index's `stop` writes one), anything else is a
  steer; and what the machine's note about it says.

The theorems tie each to the other side of its convention: `rebuild_of_write` says that what a run writes (`writeLog`: the header first, a
store text under the next handle, an event with the inbox id it admits) is exactly what `rebuild` reads back, also through the JSON codec
(`rebuild_of_written_json`, over `entry_roundtrip`); `stop_prefix_iff_cancel` and `stopId_is_cancel` say the id the writer stamps and the
prefix the reader tests are one convention, so a stop request cannot be read as a steer nor a steer as a stop. -/
namespace LungSpec
open _root_.LungSpec.System

/-! ## The rebuild -/

/-- Replay the records after the header: store texts must arrive under consecutive handles (a gap or repeat is refused, never repaired), events
are collected in order, and the inbox id an event admitted is remembered (newest first, as the seen-list is kept). Other records change nothing. -/
def rebuildBody : List Entry → Array String → Array SEvent → List String → Except String (Array String × Array SEvent × List String)
  | [], s, e, r => .ok (s, e, r)
  | .put h t :: es, s, e, r =>
    if h != s.size then throw s!"journal: store record {h} out of order" else rebuildBody es (s.push t) e r
  | .ev x src :: es, s, e, r => rebuildBody es s (e.push x) (match src with | some i => i :: r | none => r)
  | .header _ :: es, s, e, r => rebuildBody es s e r
  | .record _ _ :: es, s, e, r => rebuildBody es s e r

/-- The first header record's text, if any: the limits the run began under. -/
def headerOf (es : List Entry) : Option String :=
  match es.find? (fun | .header _ => true | _ => false) with
  | some (.header t) => some t
  | _ => none

/-- **What a journal holds.** `parse` reads the header's text as the run's limits (the driver's type, its codec); without a header, or with a header
that does not parse, the journal is refused, before anything else is looked at. -/
def rebuild {L : Type} (parse : String → Option L) (entries : Array Entry) :
    Except String (L × Array String × List SEvent × List String) := do
  let es := entries.toList
  let some hj := headerOf es | throw "journal has no header record"
  let some lim := parse hj | throw "journal header is not a limits record"
  let (store, evs, srcs) ← rebuildBody es #[] #[] []
  pure (lim, store, evs.toList, srcs)

/-- What a run does to its journal, after the header. -/
inductive Op where
  | put (text : String)
  | ev (e : SEvent) (src : Option String)
  | record (kind json : String)

/-- The records a run writes, in order: the limits first, then each op; a stored text takes the next handle (the store's size, as `Store.put` does). -/
def writeBody : Nat → List Op → List Entry
  | _, [] => []
  | n, .put t :: ops => .put n t :: writeBody (n + 1) ops
  | n, .ev e src :: ops => .ev e src :: writeBody n ops
  | n, .record k j :: ops => .record k j :: writeBody n ops

def writeLog (hdr : String) (ops : List Op) : List Entry := .header hdr :: writeBody 0 ops

/-- The store a run wrote, the events it recorded, and the inbox ids it admitted (newest first). -/
def Op.texts : List Op → List String
  | [] => []
  | .put t :: ops => t :: Op.texts ops
  | _ :: ops => Op.texts ops

def Op.events : List Op → List SEvent
  | [] => []
  | .ev e _ :: ops => e :: Op.events ops
  | _ :: ops => Op.events ops

def Op.sources : List Op → List String
  | [] => []
  | .ev _ (some i) :: ops => Op.sources ops ++ [i]
  | _ :: ops => Op.sources ops

theorem headerOf_writeLog (hdr : String) (ops : List Op) : headerOf (writeLog hdr ops) = some hdr := by
  simp [headerOf, writeLog]

theorem rebuildBody_write (ops : List Op) : ∀ (n : Nat) (s : Array String) (e : Array SEvent) (r : List String), s.size = n →
    rebuildBody (writeBody n ops) s e r = .ok (s ++ (Op.texts ops).toArray, e ++ (Op.events ops).toArray, Op.sources ops ++ r) := by
  induction ops with
  | nil => intro n s e r _; simp [writeBody, rebuildBody, Op.texts, Op.events, Op.sources]
  | cons o os ih =>
    intro n s e r hs
    cases o with
    | put t =>
      simp only [writeBody, rebuildBody, Op.texts, hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih (n + 1) (s.push t) e r (by simp [hs])]
      simp [Op.events, Op.sources]
    | ev x src =>
      cases src <;> simp only [writeBody, rebuildBody, Op.texts, Op.events, Op.sources] <;> rw [ih n _ _ _ hs] <;> simp
    | record k j =>
      simp only [writeBody, rebuildBody, Op.texts, Op.events, Op.sources]
      exact ih n s e r hs

/-- **Rebuilding what a run wrote gives back what it wrote.** Whatever the run stored, recorded and admitted, in whatever order, a journal with its
limits first rebuilds to those limits, exactly that store (handles consecutive from 0), exactly those events in order, and exactly the inbox ids
admitted (newest first). The round trip with the writer. -/
theorem rebuild_of_write {L : Type} (parse : String → Option L) (lim : L) (hdr : String) (hp : parse hdr = some lim) (ops : List Op) :
    rebuild parse (writeLog hdr ops).toArray = .ok (lim, (Op.texts ops).toArray, Op.events ops, Op.sources ops) := by
  have h := rebuildBody_write ops 0 #[] #[] [] rfl
  have hh : headerOf (writeLog hdr ops).toArray.toList = some hdr := by simpa using headerOf_writeLog hdr ops
  have hb : rebuildBody (writeLog hdr ops).toArray.toList #[] #[] [] = .ok ((Op.texts ops).toArray, (Op.events ops).toArray, Op.sources ops) := by
    simp only [writeLog, rebuildBody]
    simpa using h
  unfold rebuild
  simp only [hh, hp, hb]
  rfl

/-- Through the codec too: every record the run writes reads back from its JSON line (`entry_roundtrip`), and the journal so read rebuilds to what was written. -/
theorem rebuild_of_written_json {L : Type} (parse : String → Option L) (lim : L) (hdr : String) (hp : parse hdr = some lim) (ops : List Op) :
    ((writeLog hdr ops).mapM (fun en => Entry.ofJson (Entry.toJson en))).map (fun es => rebuild parse es.toArray) =
      .ok (.ok (lim, (Op.texts ops).toArray, Op.events ops, Op.sources ops)) := by
  have hm : ∀ l : List Entry, l.mapM (fun en => Entry.ofJson (Entry.toJson en)) = .ok l := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.mapM_cons]
      rw [entry_roundtrip, ih]
      rfl
  rw [hm]
  simp [Except.map, rebuild_of_write parse lim hdr hp ops]

/-- A journal with no header is refused (not guessed at: a replay needs the profile the run had). -/
theorem rebuild_needs_header {L : Type} (parse : String → Option L) (entries : Array Entry) (h : headerOf entries.toList = none) :
    rebuild parse entries = .error "journal has no header record" := by
  simp [rebuild, h, throw, throwThe, MonadExceptOf.throw]

/-- A header that is not a limits record is refused. -/
theorem rebuild_needs_limits {L : Type} (parse : String → Option L) (entries : Array Entry) (hdr : String) (h : headerOf entries.toList = some hdr)
    (hp : parse hdr = none) : rebuild parse entries = .error "journal header is not a limits record" := by
  simp [rebuild, h, hp, throw, throwThe, MonadExceptOf.throw]

/-- **A gap in the store is refused, never repaired.** A stored text whose handle is not the next one fails the whole rebuild. -/
theorem rebuildBody_out_of_order (h : Nat) (t : String) (es : List Entry) (s : Array String) (e : Array SEvent) (r : List String)
    (hh : h ≠ s.size) : rebuildBody (.put h t :: es) s e r = .error s!"journal: store record {h} out of order" := by
  simp [rebuildBody, hh]
  rfl

/-! ## The inbox kind -/

/-- The id prefix a stop request carries. -/
def stopPrefix : String := "stop-"

/-- What an inbox item asks, from its id alone: a stop request or a steer. -/
def kindOfId (id : String) : ItemKind := if id.startsWith stopPrefix then .stop else .steer

/-- The id the instance index stamps on a stop request (`n`: the time it was written). -/
def stopId (n : Nat) : String := stopPrefix ++ toString n

/-- The id the interpreter stamps on a message from a member that finished (`n`: time, `h`: hash of the text). -/
def pumpId (n : Nat) (h : UInt64) : String := "pump-" ++ toString n ++ "-" ++ toString h

/-- The item the interpreter admits for a listed inbox id: from the commissioner, kind by the id. -/
def pollItem (id : String) : InboxItem := ⟨id, 1, .owner, kindOfId id⟩

/-- The note the agent reads for an admitted item. -/
def itemNote (k : ItemKind) (text : String) : String :=
  match k with
  | .stop => "[stop requested: " ++ text ++ "]"
  | .steer => "[steer from your parent: " ++ text ++ "]"

/-- The word the log prints for it. -/
def itemLabel : ItemKind → String
  | .stop => "stop"
  | .steer => "steer"

/-- **An inbox item becomes a cancel exactly when its id starts with `stop-`.** -/
theorem stop_prefix_iff_cancel (cap : Nat) (id : String) (h n : Nat) :
    inboxEvent cap (pollItem id) h n = .cancel ↔ id.startsWith "stop-" = true := by
  unfold inboxEvent pollItem kindOfId stopPrefix
  by_cases hs : id.startsWith "stop-" = true <;> simp [hs]

/-- The id the writer stamps is the prefix the reader tests: a stop request written by `stop` is always read as a cancel. -/
theorem stopId_is_cancel (cap : Nat) (n h sz : Nat) : inboxEvent cap (pollItem (stopId n)) h sz = .cancel := by
  rw [stop_prefix_iff_cancel]
  simp [stopId, stopPrefix]

/-- …and a member's message is never read as a stop: it is delivered. -/
theorem pumpId_not_cancel (cap : Nat) (n : Nat) (hh : UInt64) (h sz : Nat) : inboxEvent cap (pollItem (pumpId n hh)) h sz ≠ .cancel := by
  rw [Ne, stop_prefix_iff_cancel]
  simp [pumpId]

/-- The kind a note is written for is the kind the machine acts on: a stop note is for a cancel, a steer note for a delivery. -/
theorem note_kind_matches (cap : Nat) (id : String) (h n : Nat) :
    (kindOfId id = .stop ↔ inboxEvent cap (pollItem id) h n = .cancel) := by
  rw [stop_prefix_iff_cancel]
  unfold kindOfId stopPrefix
  by_cases hs : id.startsWith "stop-" = true <;> simp [hs]

end LungSpec
