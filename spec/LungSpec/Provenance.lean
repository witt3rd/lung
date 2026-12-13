import LungSpec.InterpPlan
/-! # Provenance: who wrote an inbox item, through which channel, and what it is (decision 0016 section 2, D2; slice S1)

Today every inbox item is "sender 1, channel owner" and a stop was a file whose name started with `stop-` (`pollItem`, `kindOfId`, removed with S3): a new producer would turn a stranger's text into an
order from the owner. This module is the fix as a specification, and nothing calls it yet (the next commit, S2, wires it into the directory inbox; D1/D2 put the door in front).

* **`Kind`**: the closed alphabet of what an item is (events `steer stop message hook report`, levels `tick change alarm overflow`). Adding one is a spec change.
* **`Provenance`**: the signer, the channel (`owner | peer | observer`, the machine's own `Channel`), the kind and the origin (the source's own principal: a claim, shown as data).
* **The envelope** (`Stamped`) is the file's text: a fixed header (magic, `kind`, `signer`, `channel`, `origin`, a blank line) and then the payload, which is the rest of the text, byte for byte.
  `decode_encode` is the round trip; `provenance_ignores_payload` says no payload, whatever it looks like, can change what the header says. The item's **id is not in the envelope**: it is the
  file's name (the backend's key), so an envelope cannot disagree with the name it is filed under.
* **What the machine sees** (`toItem`): sender, channel and kind **from the stamp, never from the text**. Owner: the commissioner's id, a steer buffered (`steer_buffers`) or, for kind
  `stop`, a cancel. A peer: another id, so a follow-up in the bounded ring. An observer: the observer's delivery, which starts nothing (`an_observer_cannot_prompt`, `Turn`). A `stop` from
  anyone but the owner is **not** a cancel (`stop_needs_owner`); a level kind is never an inbox item (`level_never_pushed`).
* **Reading a file** (`readE`): an envelope is read by its stamp; a text that claims to be an envelope (its first line starts with the magic) and does not decode is an observer's message and
  nothing more (`malformed_never_owner`); any other text is the bare file of today, read exactly as `pollItem` reads it (`bare_is_legacy`: the compatibility rung, removed with the prefix in S3).

What is **not** proved: that the files hold what the writers wrote (the filesystem's), and that the stamp is true. **The limit, stated plainly: until the door, the stamp is only as true as who can write the inbox directory (same uid): identification, not authorization.** (Anyone with write access to an inbox
directory can stamp anything; the door's registry, D2, is what makes the stamp identification.) -/
namespace LungSpec.Provenance
open LungSpec LungSpec.System

/-! ## The kinds -/

/-- What an item is. Events carry a payload; levels are conditions re-asserted by a producer and leave no payload. -/
inductive Kind where
  | steer | stop | message | hook | report
  | tick | change | alarm | overflow
  deriving DecidableEq, Repr

def Kind.all : List Kind := [.steer, .stop, .message, .hook, .report, .tick, .change, .alarm, .overflow]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

/-- A level is a condition, not a fact that happened once. -/
def Kind.isLevel : Kind → Bool
  | .tick | .change | .alarm | .overflow => true
  | _ => false

def Kind.label : Kind → String
  | .steer => "steer" | .stop => "stop" | .message => "message" | .hook => "hook" | .report => "report"
  | .tick => "tick" | .change => "change" | .alarm => "alarm" | .overflow => "overflow"

def Kind.ofLabel (s : String) : Option Kind := Kind.all.find? (fun k => k.label == s)

theorem Kind.ofLabel_label (k : Kind) : Kind.ofLabel k.label = some k := by cases k <;> decide

theorem Kind.label_noNewline (k : Kind) : '\n' ∉ k.label.toList := by cases k <;> decide

def chanLabel : Channel → String
  | .owner => "owner" | .peer => "peer" | .observer => "observer"

def chanOfLabel : String → Option Channel
  | "owner" => some .owner | "peer" => some .peer | "observer" => some .observer | _ => none

theorem chanOfLabel_chanLabel (c : Channel) : chanOfLabel (chanLabel c) = some c := by cases c <;> decide

theorem chanLabel_noNewline (c : Channel) : '\n' ∉ (chanLabel c).toList := by cases c <;> decide

/-! ## The stamp and the envelope -/

/-- Who wrote the item and what it is: stamped from the writer's registration, never read from the text. -/
structure Provenance where
  signer  : String
  channel : Channel
  kind    : Kind
  origin  : String
  deriving DecidableEq

/-- The envelope, the file's content: the stamp and the payload (bytes the agent reads as data). -/
structure Stamped where
  prov    : Provenance
  payload : String
  deriving DecidableEq

/-- A header field is one line: the free-text fields (signer, origin) hold no newline. The writer refuses what is not well-formed (`encode?`). -/
def Stamped.Wf (e : Stamped) : Prop := '\n' ∉ e.prov.signer.toList ∧ '\n' ∉ e.prov.origin.toList

instance (e : Stamped) : Decidable e.Wf := inferInstanceAs (Decidable (_ ∧ _))

/-! ### The codec, over lists of characters (a `String` is read as its `toList`) -/

/-- The first line of an envelope (before its newline). -/
def magic : List Char := "lung-envelope 1".toList

/-- The line before the first newline and the rest after it; none when there is no newline. -/
def takeLine : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c = '\n' then some ([], cs) else (takeLine cs).map fun (l, r) => (c :: l, r)

theorem takeLine_append (a b : List Char) (h : '\n' ∉ a) : takeLine (a ++ '\n' :: b) = some (a, b) := by
  induction a with
  | nil => simp [takeLine]
  | cons c cs ih =>
    have hc : c ≠ '\n' := fun e => h (by simp [e])
    have hcs : '\n' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [takeLine, hc, ih hcs]

/-- Drop an expected prefix. -/
def dropPre : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p = c then dropPre ps cs else none

theorem dropPre_append (p r : List Char) : dropPre p (p ++ r) = some r := by
  induction p with
  | nil => simp [dropPre]
  | cons c cs ih => simp [dropPre, ih]

/-- `name SP value LF`. -/
def line (name : String) (v : List Char) : List Char := name.toList ++ ' ' :: (v ++ ['\n'])

/-- Read one line `name SP value LF`. -/
def getField (name : String) (l : List Char) : Option (List Char × List Char) :=
  (dropPre (name.toList ++ [' ']) l).bind takeLine

theorem getField_line (name : String) (v r : List Char) (h : '\n' ∉ v) : getField name (line name v ++ r) = some (v, r) := by
  have : line name v ++ r = (name.toList ++ [' ']) ++ (v ++ '\n' :: r) := by simp [line]
  rw [this, getField, dropPre_append]
  exact takeLine_append v r h

/-- The envelope as characters: magic, four header lines, a blank line, the payload. -/
def encodeL (e : Stamped) : List Char :=
  magic ++ '\n' :: (line "kind" e.prov.kind.label.toList ++ line "signer" e.prov.signer.toList ++ line "channel" (chanLabel e.prov.channel).toList
    ++ line "origin" e.prov.origin.toList ++ '\n' :: e.payload.toList)

/-- Read an envelope: every header line in order, then the blank line, then the payload is all that is left. A kind or channel that is not in the alphabets is refused. -/
def decodeL (l : List Char) : Option Stamped := do
  let r0 ← dropPre (magic ++ ['\n']) l
  let (k, r1) ← getField "kind" r0
  let (s, r2) ← getField "signer" r1
  let (c, r3) ← getField "channel" r2
  let (o, r4) ← getField "origin" r3
  let p ← dropPre ['\n'] r4
  let kind ← Kind.ofLabel (String.ofList k)
  let chan ← chanOfLabel (String.ofList c)
  pure ⟨⟨String.ofList s, chan, kind, String.ofList o⟩, String.ofList p⟩

/-- The text of an envelope. -/
def encode (e : Stamped) : String := String.ofList (encodeL e)

/-- Read a text as an envelope. -/
def decode (s : String) : Option Stamped := decodeL s.toList

/-- The writer's side: a text for a well-formed envelope, nothing for one the reader could not read back. -/
def encode? (e : Stamped) : Option String := if e.Wf then some (encode e) else none

/-- **The round trip.** What a writer writes, a reader reads back: the stamp and the payload exactly, whatever the payload holds (newlines, header-looking lines, anything). -/
theorem decode_encode (e : Stamped) (h : e.Wf) : decode (encode e) = some e := by
  obtain ⟨hs, ho⟩ := h
  obtain ⟨⟨s, c, k, o⟩, p⟩ := e
  simp only [decode, encode, String.toList_ofList, encodeL, decodeL]
  have hl : magic ++ '\n' :: (line "kind" k.label.toList ++ line "signer" s.toList ++ line "channel" (chanLabel c).toList ++ line "origin" o.toList ++ '\n' :: p.toList) =
      (magic ++ ['\n']) ++ (line "kind" k.label.toList ++ (line "signer" s.toList ++ (line "channel" (chanLabel c).toList ++ (line "origin" o.toList ++ (['\n'] ++ p.toList))))) := by
    simp
  rw [hl, dropPre_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [getField_line _ _ _ (Kind.label_noNewline k)]
  simp only [Option.bind_some]
  rw [getField_line _ _ _ hs]
  simp only [Option.bind_some]
  rw [getField_line _ _ _ (chanLabel_noNewline c)]
  simp only [Option.bind_some]
  rw [getField_line _ _ _ ho]
  simp only [Option.bind_some]
  rw [dropPre_append]
  simp [Kind.ofLabel_label, chanOfLabel_chanLabel]

theorem encode?_wf (e : Stamped) (t : String) (h : encode? e = some t) : e.Wf ∧ t = encode e := by
  unfold encode? at h
  split at h
  · rename_i hw; cases h; exact ⟨hw, rfl⟩
  · cases h

/-- A prefix that was dropped is a prefix. -/
theorem dropPre_some (p l r : List Char) (h : dropPre p l = some r) : l = p ++ r := by
  induction p generalizing l with
  | nil => simp [dropPre] at h; simp [h]
  | cons c cs ih =>
    cases l with
    | nil => simp [dropPre] at h
    | cons d ds =>
      simp only [dropPre] at h
      split at h
      · rename_i hc; subst hc; simp [ih ds h]
      · cases h

/-! ## What the machine sees: sender, channel and kind from the stamp, never from the text -/

/-- The machine's names for the three speakers: the commissioner (the id `pollItem` has always stamped), a peer, an observer. -/
def parentId : ActorId := 1
def peerId : ActorId := 2
def observerId : ActorId := 3

def senderOf : Channel → ActorId
  | .owner => parentId | .peer => peerId | .observer => observerId

theorem senderOf_peer_ne_parent : senderOf .peer ≠ parentId := by decide

/-- The channel an item enters on: its stamped channel, except that a level is not an inbox item at all and is held at the observer's. -/
def effChannel (p : Provenance) : Channel := if p.kind.isLevel then .observer else p.channel

/-- A stop is a cancel only from the owner channel; from anyone else it is a message. -/
def itemKind (p : Provenance) : ItemKind := if p.kind = .stop ∧ p.channel = .owner then .stop else .steer

/-- The item the machine admits for a stamped envelope filed under `id`. **It takes the stamp and not the payload**: the type has no way to read the text. -/
def toItem (id : String) (p : Provenance) : InboxItem := ⟨id, senderOf (effChannel p), effChannel p, itemKind p⟩

/-- **A stop needs the owner.** Only an owner-channel `stop` is an item of kind stop (and so a cancel). -/
theorem stop_needs_owner (id : String) (p : Provenance) (h : (toItem id p).kind = .stop) : p.channel = .owner ∧ p.kind = .stop := by
  unfold toItem itemKind at h
  by_cases hc : p.kind = .stop ∧ p.channel = .owner
  · exact ⟨hc.2, hc.1⟩
  · simp [hc] at h

/-- …and an owner `stop` is a cancel, journaled with the item's id (`stop_item_is_cancel`). -/
theorem owner_stop_is_cancel (cap : Nat) (id : String) (p : Provenance) (ho : p.channel = .owner) (hk : p.kind = .stop) (h n : Nat) :
    inboxEvent cap (toItem id p) h n = .cancel := by
  apply stop_item_is_cancel
  simp [toItem, itemKind, ho, hk]

/-- **A level is never pushed**: if an envelope of a level kind reaches an inbox it is an observer's message and nothing else. -/
theorem level_never_pushed (id : String) (p : Provenance) (hl : p.kind.isLevel = true) :
    (toItem id p).channel = .observer ∧ (toItem id p).kind = .steer := by
  have : p.kind ≠ .stop := by intro e; simp [e, Kind.isLevel] at hl
  simp [toItem, effChannel, itemKind, hl, this]

/-- **Only the owner channel is the owner.** An item enters as the owner's exactly when it was stamped owner and is not a level. -/
theorem owner_item_iff (id : String) (p : Provenance) : (toItem id p).channel = .owner ↔ p.channel = .owner ∧ p.kind.isLevel = false := by
  unfold toItem effChannel
  by_cases hl : p.kind.isLevel = true <;> simp [hl]

/-- **An observer's item starts nothing and is never a cancel**: the machine's input is a delivery on the observer channel (`an_observer_cannot_prompt`; the agent refuses it with `forbidden` and keeps its state). -/
theorem observer_item_starts_nothing (cap : Nat) (id : String) (p : Provenance) (hc : (toItem id p).channel = .observer) (h n : Nat) :
    inboxEvent cap (toItem id p) h n = .deliver .observer ⟨observerId, resultPayload cap h n⟩ := by
  have hc' : effChannel p = .observer := hc
  have hk : itemKind p = .steer := by
    unfold itemKind
    by_cases hs : p.kind = .stop ∧ p.channel = .owner
    · exfalso
      have : effChannel p = .owner := by simp [effChannel, hs.1, hs.2, Kind.isLevel]
      rw [hc'] at this; cases this
    · simp [hs]
  simp [inboxEvent, toItem, hk, hc', senderOf]

/-- **A peer's item is a follow-up**: its sender is not the commissioner, so the bounded ring takes it (`followup_buffers`, refused by its own bound only: `followup_refused_when_full`). -/
theorem peer_item_is_followup (cap : Nat) (id : String) (p : Provenance) (hc : p.channel = .peer) (hl : p.kind.isLevel = false) (h n : Nat) :
    inboxEvent cap (toItem id p) h n = .deliver .peer ⟨peerId, resultPayload cap h n⟩ ∧ peerId ≠ parentId := by
  refine ⟨?_, by decide⟩
  simp [inboxEvent, toItem, effChannel, itemKind, senderOf, hc, hl]

/-- The owner's non-stop item is the commissioner's steer (`steer_buffers`). -/
theorem owner_item_is_steer (cap : Nat) (id : String) (p : Provenance) (hc : p.channel = .owner) (hl : p.kind.isLevel = false) (hs : p.kind ≠ .stop) (h n : Nat) :
    inboxEvent cap (toItem id p) h n = .deliver .owner ⟨parentId, resultPayload cap h n⟩ := by
  simp [inboxEvent, toItem, effChannel, itemKind, senderOf, hc, hl, hs]

/-! ## Reading a file -/

/-- Does a text claim to be an envelope: does it start with the magic's word? (Any version: a text that claims and does not decode is not read as anything more than a stranger's message.) -/
def claims (s : String) : Bool := decide ("lung-envelope".toList <+: s.toList)

/-- **A text that decodes claims**: anything the reader takes as an envelope began with the magic. -/
theorem decode_claims (s : String) (e : Stamped) (h : decode s = some e) : claims s = true := by
  unfold decode decodeL at h
  cases h0 : dropPre (magic ++ ['\n']) s.toList with
  | none => simp [h0] at h
  | some r0 =>
    have hs := dropPre_some _ _ _ h0
    simp only [claims, decide_eq_true_eq]
    rw [hs]
    have : "lung-envelope".toList <+: magic := by decide
    exact this.trans (by simp)

/-- The stamp of a text that claims to be an envelope and is not one: nobody's. -/
def malformedProv : Provenance := ⟨"", .observer, .message, ""⟩

/-- An item as the interpreter takes it from the inbox: the machine's item, the stamp it came with (none for a bare file) and the text the agent reads. -/
structure AdmitE where
  item : InboxItem
  prov : Option Provenance
  text : String

/-- Read the file `id` holding `text`. An envelope is read by its stamp; a text that claims to be one and does not decode is a stranger's message; any other text is the bare file of today
(sender 1, channel owner, always a steer: `pollItem`; no name makes a file a stop). -/
def readE (id text : String) : AdmitE :=
  match decode text with
  | some e => ⟨toItem id e.prov, some e.prov, e.payload⟩
  | none =>
    if claims text then ⟨toItem id malformedProv, some malformedProv, text⟩ else ⟨pollItem id, none, text⟩

theorem readE_id (id text : String) : (readE id text).item.id = id := by
  unfold readE
  cases decode text <;> simp only [] <;> (try split) <;> simp [toItem, pollItem]

/-- **Reading what was written.** -/
theorem readE_encode (id : String) (e : Stamped) (h : e.Wf) : readE id (encode e) = ⟨toItem id e.prov, some e.prov, e.payload⟩ := by
  simp [readE, decode_encode e h]

/-- **A bare file is the file of today**, byte for byte: same item as `pollItem`, same text. -/
theorem bare_is_legacy (id text : String) (h : claims text = false) : readE id text = ⟨pollItem id, none, text⟩ := by
  unfold readE
  cases hd : decode text with
  | some e => rw [decode_claims text e hd] at h; cases h
  | none => simp [h]

/-- **A malformed envelope is never obeyed**: a text that claims to be an envelope and does not decode is an observer's message. -/
theorem malformed_never_owner (id text : String) (hd : decode text = none) (hc : claims text = true) :
    (readE id text).item.channel = .observer ∧ (readE id text).item.kind = .steer := by
  unfold readE
  simp [hd, hc, toItem, effChannel, itemKind, malformedProv, Kind.isLevel]

/-- **The owner's channel has two sources and no third**: an item is the owner's only if its stamp said owner (and it is no level), or it is a bare file. -/
theorem owner_only_from_stamp (id text : String) (h : (readE id text).item.channel = .owner) :
    (∃ e, decode text = some e ∧ e.prov.channel = .owner ∧ e.prov.kind.isLevel = false) ∨ (claims text = false ∧ readE id text = ⟨pollItem id, none, text⟩) := by
  cases hd : decode text with
  | some e =>
    left
    refine ⟨e, rfl, ?_⟩
    have := (owner_item_iff id e.prov).1 (by simpa [readE, hd] using h)
    exact this
  | none =>
    right
    by_cases hc : claims text = true
    · have := (malformed_never_owner id text hd hc).1
      rw [this] at h; cases h
    · have hc' : claims text = false := by simpa using hc
      exact ⟨hc', bare_is_legacy id text hc'⟩

/-- **No payload changes what the header says**: two envelopes with the same stamp and any two payloads are read as the same item, whatever the payloads contain. -/
theorem provenance_ignores_payload (id : String) (pv : Provenance) (p1 p2 : String) (h : (Stamped.mk pv p1).Wf) :
    (readE id (encode ⟨pv, p1⟩)).item = (readE id (encode ⟨pv, p2⟩)).item ∧ (readE id (encode ⟨pv, p1⟩)).prov = (readE id (encode ⟨pv, p2⟩)).prov := by
  have h2 : (Stamped.mk pv p2).Wf := h
  rw [readE_encode id _ h, readE_encode id _ h2]
  exact ⟨rfl, rfl⟩

/-- The note the agent reads for an admitted item: the owner's items are worded as they always were (`itemNote`); anything else says what it is and who stamped it. -/
def AdmitE.note (a : AdmitE) : String :=
  match a.prov with
  | some p => if a.item.channel = .owner then itemNote a.item.kind a.text
      else "[" ++ p.kind.label ++ " from " ++ chanLabel a.item.channel ++ " " ++ p.signer ++ ": " ++ a.text ++ "]"
  | none => itemNote a.item.kind a.text

/-- The line the log prints for it. -/
def AdmitE.log (a : AdmitE) : String :=
  "[" ++ (match a.prov with | some p => p.kind.label | none => itemLabel a.item.kind) ++ "] " ++ a.item.id ++ ": " ++ a.text.take 100

/-- The item `InterpPlan.pollEvent` takes (it needs the item and the text; the stamp has already done its work). -/
def AdmitE.toAdmit (a : AdmitE) : InterpPlan.Admit := ⟨a.item, a.text⟩

/-- What `intake` does, over the interpreter's items (the first of each id not yet recorded, in order). -/
def intakeE : List String → List AdmitE → List AdmitE
  | _, [] => []
  | seen, a :: as => if a.item.id ∈ seen then intakeE seen as else a :: intakeE (a.item.id :: seen) as

/-- **It is `intake`.** -/
theorem intakeE_items (as : List AdmitE) : ∀ seen, (intakeE seen as).map (·.item) = intake seen (as.map (·.item)) := by
  induction as with
  | nil => intro seen; simp [intakeE, intake]
  | cons a as ih =>
    intro seen
    by_cases h : a.item.id ∈ seen
    · simp [intakeE, intake, h, ih seen]
    · simp [intakeE, intake, h, ih (a.item.id :: seen)]

/-- The items to take in from a listing `(id, text)`: each file read by its stamp, then `intake`. -/
def admitsE (seen : List String) (items : List (String × String)) : List AdmitE := intakeE seen (items.map fun it => readE it.1 it.2)

def admitIdsE (seen : List String) (items : List (String × String)) : List String := (admitsE seen items).map (·.item.id)

theorem admitIdsE_eq (seen : List String) (items : List (String × String)) :
    admitIdsE seen items = (intake seen ((items.map fun it => readE it.1 it.2).map (·.item))).map (·.id) := by
  rw [← intakeE_items]; simp [admitIdsE, admitsE]

/-- No id is admitted twice. -/
theorem admitIdsE_nodup (seen : List String) (items : List (String × String)) : (admitIdsE seen items).Nodup := by
  rw [admitIdsE_eq]; exact intake_nodup _ seen

/-- Nothing already recorded is admitted. -/
theorem admitIdsE_fresh (seen : List String) (items : List (String × String)) : ∀ i ∈ admitIdsE seen items, i ∉ seen := by
  intro i hi
  rw [admitIdsE_eq] at hi
  simp only [List.mem_map] at hi
  obtain ⟨o, ho, rfl⟩ := hi
  exact intake_fresh _ seen o ho

/-- Nothing is invented: what is admitted is listed. -/
theorem admitIdsE_listed (seen : List String) (items : List (String × String)) : ∀ i ∈ admitIdsE seen items, i ∈ items.map (·.1) := by
  intro i hi
  rw [admitIdsE_eq] at hi
  simp only [List.mem_map] at hi
  obtain ⟨o, ho, rfl⟩ := hi
  have := (intake_sublist _ seen).subset ho
  simp only [List.mem_map] at this ⊢
  obtain ⟨_, ⟨it, hit, rfl⟩, hid⟩ := this
  exact ⟨it, hit, by rw [← hid]; exact (readE_id _ _).symm⟩

/-- **Exactly once.** Once the admitted ids are recorded, listing the same items again admits nothing, whatever they are stamped. -/
theorem admitsE_idempotent (seen : List String) (items : List (String × String)) : admitsE (admitIdsE seen items ++ seen) items = [] := by
  have h := intakeE_items (items.map fun it => readE it.1 it.2) (admitIdsE seen items ++ seen)
  have h2 : intake (admitIdsE seen items ++ seen) ((items.map fun it => readE it.1 it.2).map (·.item)) = [] := by
    rw [admitIdsE_eq]; exact intake_idempotent _ seen
  rw [h2] at h
  simpa [admitsE] using h

/-! ## The writer's side: what a writer puts in the file (slice S3) -/

/-- A free field made one line: a newline becomes a space (a writer's own ids and names have none; this makes the writer total, never able to write what the reader cannot read). -/
def oneLine (s : String) : String := s.map fun c => if c = '\n' then ' ' else c

theorem oneLine_noNewline (s : String) : '\n' ∉ (oneLine s).toList := by
  simp only [oneLine, String.toList_map, List.mem_map]
  rintro ⟨c, _, hc⟩
  by_cases h : c = '\n' <;> simp [h] at hc

theorem oneLine_id (s : String) (h : '\n' ∉ s.toList) : oneLine s = s := by
  apply String.ext
  simp only [oneLine, String.toList_map]
  have : ∀ c ∈ s.toList, (if c = '\n' then ' ' else c) = c := by
    intro c hc
    have : c ≠ '\n' := fun e => h (e ▸ hc)
    simp [this]
  rw [List.map_congr_left this]; simp

def Provenance.clean (p : Provenance) : Provenance := { p with signer := oneLine p.signer, origin := oneLine p.origin }

/-- The text a writer files: the envelope of its stamp (made well-formed) and the payload. Total. -/
def filed (p : Provenance) (payload : String) : String := encode ⟨p.clean, payload⟩

theorem clean_wf (p : Provenance) (pl : String) : (Stamped.mk p.clean pl).Wf := ⟨oneLine_noNewline _, oneLine_noNewline _⟩

/-- **A writer's text is read back whole**: what `filed` writes is read as its (cleaned) stamp and exactly its payload. -/
theorem decode_filed (p : Provenance) (pl : String) : decode (filed p pl) = some ⟨p.clean, pl⟩ := decode_encode _ (clean_wf p pl)

/-- A stamp whose free fields are already one line is read back as itself. -/
theorem clean_id (p : Provenance) (h : (Stamped.mk p "").Wf) : p.clean = p := by
  obtain ⟨hs, ho⟩ := h
  simp [Provenance.clean, oneLine_id _ hs, oneLine_id _ ho]

theorem readE_filed (id : String) (p : Provenance) (pl : String) : readE id (filed p pl) = ⟨toItem id p.clean, some p.clean, pl⟩ := by
  simp [filed, readE_encode id _ (clean_wf p pl)]

/-- The stamp of an owner-channel writer (the commissioner: the operator's CLI, a steward steering its crew, the chief steering a steward). -/
def ownerStamp (signer origin : String) (k : Kind) : Provenance := ⟨signer, .owner, k, origin⟩

/-- The stamp of a writer that is not the commissioner (a member reporting to the one that started it). -/
def peerStamp (signer origin : String) (k : Kind) : Provenance := ⟨signer, .peer, k, origin⟩

/-- The id the operator's CLI gives a stop it files (`n`: the time). Nothing reads the name: a stop is a stop by its kind. -/
def stopItemId (n : Nat) : String := "halt-" ++ toString n

/-- The stamps the migrated writers use (the signer names are the registry's, until the door stands in front of the directory): the operator's stop, a steward or the chief steering the member it commissioned, a member reporting back. -/
def stopStamp (n : Nat) : Provenance := ownerStamp "owner-cli" ("owner:" ++ toString n) .stop
def steerStamp (signer corr : String) : Provenance := ownerStamp signer corr .steer
def memberReport : Provenance := peerStamp "member" "pump" .report

/-- The files the writers write: the text of each, stamped. -/
def stopText (n : Nat) (reason : String) : String := filed (stopStamp n) reason
def stewardText (corr text : String) : String := filed (steerStamp "steward" corr) text
/-- The chief's item for the steward of ask `n`, given how many items its inbox holds: the correlation id (a repeat of the same steer is the same item) and the text. -/
def chiefCorr (n count : Nat) : String := s!"{n}-{count + 1}"
def chiefText (n count : Nat) (text : String) : String := filed (steerStamp "chief" (chiefCorr n count)) text
def memberText (text : String) : String := filed memberReport text

/-- **A stop that the owner's writer files is a cancel**, found by its kind and by nothing in its name. -/
theorem filed_owner_stop_is_cancel (cap : Nat) (id signer origin pl : String) (h n : Nat) :
    inboxEvent cap (readE id (filed (ownerStamp signer origin .stop) pl)).item h n = .cancel := by
  rw [readE_filed]
  exact owner_stop_is_cancel cap id _ rfl rfl h n

/-- **The commissioner's steer is a steer**: from the owner channel, sender the commissioner, buffered (`steer_buffers`). -/
theorem filed_owner_steer (cap : Nat) (id signer origin pl : String) (h n : Nat) :
    inboxEvent cap (readE id (filed (ownerStamp signer origin .steer) pl)).item h n = .deliver .owner ⟨parentId, resultPayload cap h n⟩ := by
  rw [readE_filed]
  exact owner_item_is_steer cap id _ rfl rfl (by simp [Provenance.clean, ownerStamp]) h n

/-- **A member's report is a follow-up**: from the peer channel, sender not the commissioner, held by the bounded ring (`followup_buffers`). -/
theorem filed_peer_report (cap : Nat) (id signer origin pl : String) (h n : Nat) :
    inboxEvent cap (readE id (filed (peerStamp signer origin .report) pl)).item h n = .deliver .peer ⟨peerId, resultPayload cap h n⟩ := by
  rw [readE_filed]
  exact (peer_item_is_followup cap id _ rfl rfl h n).1

/-- **A writer cannot stamp a stop as anything but the owner's**: a peer's stop, filed by the same writer, is not a cancel. -/
theorem filed_peer_stop_not_cancel (cap : Nat) (id signer origin pl : String) (h n : Nat) :
    inboxEvent cap (readE id (filed (peerStamp signer origin .stop) pl)).item h n ≠ .cancel := by
  rw [readE_filed, peer_item_is_followup cap id _ rfl rfl h n |>.1]
  intro e; cases e

/-! ## Compatibility: a directory of bare files is read exactly as before -/

/-- The text `InterpPlan.admits` attaches to an id is the text of its first listing. -/
theorem textOf_cons_self (id text : String) (items : List (String × String)) : InterpPlan.textOf ((id, text) :: items) id = text := by
  simp [InterpPlan.textOf]

theorem textOf_cons_ne (id text i : String) (items : List (String × String)) (h : i ≠ id) :
    InterpPlan.textOf ((id, text) :: items) i = InterpPlan.textOf items i := by
  have : (id == i) = false := by rw [beq_eq_false_iff_ne]; exact fun e => h e.symm
  simp [InterpPlan.textOf, this]

/-- The texts attached to items none of which has the head's id are those of the tail. -/
theorem attach_congr (it : String × String) (is : List (String × String)) (l : List InboxItem) (h : ∀ m ∈ l, m.id ≠ it.1) :
    l.map (fun m => (⟨m, InterpPlan.textOf (it :: is) m.id⟩ : InterpPlan.Admit)) = l.map (fun m => ⟨m, InterpPlan.textOf is m.id⟩) := by
  apply List.map_congr_left
  intro m hm
  rw [show it = (it.1, it.2) from rfl, textOf_cons_ne _ _ _ _ (h m hm)]

/-- **Nothing changes for bare files.** If no listed text claims to be an envelope, the items admitted, with their texts, are exactly those `InterpPlan.admits` admitted: the compatibility rung, until
the writers are migrated (S3) and the prefix is retired. -/
theorem admitsE_legacy (items : List (String × String)) (hall : ∀ it ∈ items, claims it.2 = false) :
    ∀ seen, (admitsE seen items).map (fun a => (a.item, a.text)) = (InterpPlan.admits seen items).map (fun a => (a.item, a.text)) := by
  induction items with
  | nil => intro seen; simp [admitsE, InterpPlan.admits, intakeE, intake]
  | cons it is ih =>
    intro seen
    have hit : claims it.2 = false := hall it (by simp)
    have his : ∀ x ∈ is, claims x.2 = false := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have hr : readE it.1 it.2 = ⟨pollItem it.1, none, it.2⟩ := bare_is_legacy _ _ hit
    have hid : (pollItem it.1).id = it.1 := rfl
    by_cases hs : it.1 ∈ seen
    · have h1 := ih his seen
      have h2 : InterpPlan.admits seen (it :: is) = (intake seen (is.map (fun it => pollItem it.1))).map (fun m => (⟨m, InterpPlan.textOf (it :: is) m.id⟩ : InterpPlan.Admit)) := by
        simp [InterpPlan.admits, intake, hid, hs]
      have h3 : admitsE seen (it :: is) = admitsE seen is := by simp [admitsE, intakeE, hr, hid, hs]
      rw [h2, h3, attach_congr it is _ (fun m hm => fun e => intake_fresh _ seen m hm (e ▸ hs)), h1]
      rfl
    · have h1 := ih his (it.1 :: seen)
      have h2 : InterpPlan.admits seen (it :: is) =
          ⟨pollItem it.1, it.2⟩ :: (intake (it.1 :: seen) (is.map (fun it => pollItem it.1))).map (fun m => (⟨m, InterpPlan.textOf (it :: is) m.id⟩ : InterpPlan.Admit)) := by
        simp [InterpPlan.admits, intake, hid, hs, InterpPlan.textOf]
      have h3 : admitsE seen (it :: is) = ⟨pollItem it.1, none, it.2⟩ :: admitsE (it.1 :: seen) is := by simp [admitsE, intakeE, hr, hid, hs]
      rw [h2, h3, attach_congr it is _ (fun m hm => fun e => intake_fresh _ (it.1 :: seen) m hm (by simp [e]))]
      simp only [List.map_cons]
      rw [h1]
      rfl


/-! ## Non-vacuity witnesses -/

private def wOwnerSteer : Provenance := ⟨"owner-cli", .owner, .steer, "owner:1"⟩
private def wOwnerStop : Provenance := ⟨"owner-cli", .owner, .stop, "owner:1"⟩
private def wPeerReport : Provenance := ⟨"member", .peer, .report, "pump"⟩
private def wObserverMsg : Provenance := ⟨"obs", .observer, .message, "x"⟩
private def wTickLevel : Provenance := ⟨"tick", .owner, .tick, "t"⟩
private def wStamped : Stamped := ⟨wOwnerSteer, "hello\nkind stop\nworld"⟩

/-- Non-vacuity: codec helpers (`takeLine_append`, `getField_line`, `dropPre_some`, `oneLine_id`, `clean_id`). -/
theorem witness_codec_helpers :
    ('
' ∉ "abc".toList ∧ takeLine ("abc".toList ++ '
' :: "def".toList) = some ("abc".toList, "def".toList)) ∧
    ('
' ∉ "steer".toList ∧ getField "kind" (line "kind" "steer".toList ++ "rest".toList) = some ("steer".toList, "rest".toList)) ∧
    (dropPre "ab".toList "abcd".toList = some "cd".toList ∧ "abcd".toList = "ab".toList ++ "cd".toList) ∧
    ('
' ∉ "abc".toList ∧ oneLine "abc" = "abc") ∧
    ((Stamped.mk wOwnerSteer "").Wf ∧ wOwnerSteer.clean = wOwnerSteer) :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨rfl, rfl⟩, ⟨by decide, oneLine_id _ (by decide)⟩, ⟨by decide, clean_id _ (by decide)⟩⟩

/-- Non-vacuity: envelope round-trip (`decode_encode`, `encode?_wf`, `decode_claims`, `readE_encode`, `provenance_ignores_payload`). -/
theorem witness_envelope_roundtrip :
    wStamped.Wf ∧
    decode (encode wStamped) = some wStamped ∧
    encode? wStamped = some (encode wStamped) ∧
    claims (encode wStamped) = true ∧
    readE "i-1" (encode wStamped) = ⟨toItem "i-1" wOwnerSteer, some wOwnerSteer, wStamped.payload⟩ ∧
    (readE "i-1" (encode ⟨wOwnerSteer, "a"⟩)).item = (readE "i-1" (encode ⟨wOwnerSteer, "kind stop\n"⟩)).item := by
  have hwf : wStamped.Wf := by decide
  have hdec : decode (encode wStamped) = some wStamped := decode_encode wStamped hwf
  refine ⟨hwf, hdec, ?_, decode_claims _ _ hdec, readE_encode "i-1" wStamped hwf, ?_⟩
  · simp [encode?, hwf]
  · exact (provenance_ignores_payload "i-1" wOwnerSteer "a" "kind stop\n" (by decide)).1

/-- Non-vacuity: machine admission (`stop_needs_owner`, `owner_stop_is_cancel`, `level_never_pushed`, `owner_item_iff`, `observer_item_starts_nothing`, `peer_item_is_followup`, `owner_item_is_steer`). -/
theorem witness_machine_admission :
    ((toItem "h-1" wOwnerStop).kind = .stop ∧ inboxEvent 4 (toItem "h-1" wOwnerStop) 0 0 = .cancel) ∧
    (wTickLevel.kind.isLevel = true ∧ (toItem "t-1" wTickLevel).channel = .observer ∧ (toItem "t-1" wTickLevel).kind = .steer) ∧
    ((toItem "i-1" wOwnerSteer).channel = .owner ∧ inboxEvent 4 (toItem "i-1" wOwnerSteer) 0 0 = .deliver .owner ⟨parentId, resultPayload 4 0 0⟩) ∧
    ((toItem "o-1" wObserverMsg).channel = .observer ∧ inboxEvent 4 (toItem "o-1" wObserverMsg) 0 0 = .deliver .observer ⟨observerId, resultPayload 4 0 0⟩) ∧
    (wPeerReport.channel = .peer ∧ wPeerReport.kind.isLevel = false ∧ inboxEvent 4 (toItem "m-1" wPeerReport) 0 0 = .deliver .peer ⟨peerId, resultPayload 4 0 0⟩) :=
  ⟨⟨rfl, owner_stop_is_cancel 4 "h-1" wOwnerStop rfl rfl 0 0⟩,
   ⟨rfl, rfl, rfl⟩,
   ⟨rfl, owner_item_is_steer 4 "i-1" wOwnerSteer rfl rfl (by decide) 0 0⟩,
   ⟨rfl, observer_item_starts_nothing 4 "o-1" wObserverMsg rfl 0 0⟩,
   ⟨rfl, rfl, (peer_item_is_followup 4 "m-1" wPeerReport rfl rfl 0 0).1⟩⟩

/-- Non-vacuity: file reading & legacy compatibility (`bare_is_legacy`, `malformed_never_owner`, `owner_only_from_stamp`, `textOf_cons_ne`, `attach_congr`, `admitsE_legacy`). -/
theorem witness_reading_and_legacy :
    (claims "hello" = false ∧ readE "i-1" "hello" = ⟨pollItem "i-1", none, "hello"⟩ ∧ (readE "i-1" "hello").item.channel = .owner) ∧
    (decode "lung-envelope 1\nbad" = none ∧ claims "lung-envelope 1\nbad" = true ∧ (readE "i-1" "lung-envelope 1\nbad").item.channel = .observer) ∧
    ("b" ≠ "a" ∧ InterpPlan.textOf [("a", "x"), ("b", "y")] "b" = "y") ∧
    ([pollItem "b"].map (fun m => (⟨m, InterpPlan.textOf [("a", "x"), ("b", "y")] m.id⟩ : InterpPlan.Admit)) =
      [pollItem "b"].map (fun m => ⟨m, InterpPlan.textOf [("b", "y")] m.id⟩)) ∧
    ((admitsE [] [("a", "hello")]).map (fun a => (a.item, a.text)) =
      (InterpPlan.admits [] [("a", "hello")]).map (fun a => (a.item, a.text))) := by
  have hb : claims "hello" = false := by decide
  have hm : claims "lung-envelope 1\nbad" = true := by decide
  refine ⟨⟨hb, bare_is_legacy "i-1" "hello" hb, ?_⟩,
          ⟨rfl, hm, (malformed_never_owner "i-1" "lung-envelope 1\nbad" rfl hm).1⟩,
          ⟨by decide, rfl⟩,
          attach_congr ("a", "x") [("b", "y")] [pollItem "b"] (by decide),
          admitsE_legacy [("a", "hello")] (by intro it hit; simp at hit; subst hit; exact hb) []⟩
  rw [bare_is_legacy "i-1" "hello" hb]
  rfl

/-- Non-vacuity: `owner_only_from_stamp` (stamp branch), `owner_item_iff`, and `admitsE` intake properties (`admitIdsE_fresh`, `admitIdsE_listed`, `admitsE_idempotent`). -/
example :
    ((readE "i-1" (encode wStamped)).item.channel = .owner ∧
      (∃ e, decode (encode wStamped) = some e ∧ e.prov.channel = .owner ∧ e.prov.kind.isLevel = false)) ∧
    ((toItem "i-1" wOwnerSteer).channel = .owner ↔ wOwnerSteer.channel = .owner ∧ wOwnerSteer.kind.isLevel = false) ∧
    admitIdsE ["seen-1"] [("seen-1", "a"), ("new-1", "b")] = ["new-1"] ∧
    ("new-1" ∉ (["seen-1"] : List String) ∧ "new-1" ∈ ([("seen-1", "a"), ("new-1", "b")].map (·.1))) ∧
    admitsE (admitIdsE ["seen-1"] [("seen-1", "a"), ("new-1", "b")] ++ ["seen-1"]) [("seen-1", "a"), ("new-1", "b")] = [] := by
  have hwf : wStamped.Wf := by decide
  have hch : (readE "i-1" (encode wStamped)).item.channel = .owner := by
    rw [readE_encode "i-1" wStamped hwf]; rfl
  refine ⟨⟨hch, ⟨wStamped, decode_encode wStamped hwf, rfl, rfl⟩⟩,
          owner_item_iff "i-1" wOwnerSteer,
          by decide,
          ⟨admitIdsE_fresh ["seen-1"] [("seen-1", "a"), ("new-1", "b")] "new-1" (by decide),
           admitIdsE_listed ["seen-1"] [("seen-1", "a"), ("new-1", "b")] "new-1" (by decide)⟩,
          admitsE_idempotent ["seen-1"] [("seen-1", "a"), ("new-1", "b")]⟩

end LungSpec.Provenance
