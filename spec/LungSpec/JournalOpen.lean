import LeanJson.Compat
import LungSpec.Codec
import LungSpec.JournalDrive
import VbmJournal
/-! # Opening a journal: the mode, the chain's verdict and the signature's, as data (decision 0007, the plan-record design)

`Journal.open` decided, in the handler, three things: what opening does before it reads (take the writer's place, start a new log, remove the old signature),
whether each record continues the hash chain and what it holds (the words of every refusal), and what the signature's verdict means for a journal with records
(an unsigned one is refused only when a signature is required). Here each is a function; `Journal.open` is one interpreter: it performs the `Start`, hands
the lines to `readAll`, and prints or throws what `sigNote` says. The hash is a parameter (the C substrate's `sha256`, a boundary), so the theorems hold for
every hash; that a hash is collision resistant is the implementation's assumption (`LogPort.head_binds`), not a theorem here.

* **The mode** (`start`): the writer's place is taken iff it is a writer (`start_acquire`), a new log is started iff fresh (`start_reset`), and the old signature is
  removed only when a new log is started over a signed journal (`start_dropSig`).
* **The chain** (`readLine`, `readAll`): a record is checked against the head the one before left. A record without a chain hash, with a hash that is not the
  hash of its predecessor's head and its own body, or that is not a journal record, is refused with its number (`check_nohash`, `check_forged`, `check_bad`); one
  that passes carries the new head, which binds the whole prefix (`check_head`); the fold is the lines in order (`readGo_cons`) and keeps one head and one entry per
  line (`readGo_size`). A record the written line's body would pass is read back as written (`check_sealed`).
* **The signature** (`sigNote`): the verdict of the signature check (`none`: unsigned; `some (n, tail)`: valid at record `n` with `tail` records after) is a note
  or a refusal. A signed journal is never refused here (`sigNote_signed`); an unsigned one with records is refused iff a signature is required
  (`sigNote_unsigned_refused`, `sigNote_unsigned_ok`).

What is **not** proved: that the handler performs the plan as written; the world reads (the log's lines, the signature file); the hash. `Lung.JournalOpenCheck` pins
the chain's words against the loop `Journal.open` held before, line for line. -/
open Lean

open LeanJson.Compat

namespace LungSpec.JournalOpen
open LungSpec

/-! ## The mode -/

/-- What opening does before it reads: take the writer's place, start a new empty log, remove the old signature file. -/
structure Start where
  acquire : Bool
  reset : Bool
  dropSig : Bool

/-- **The mode's plan**, from the caller's role (`writer`), whether the log is new (`fresh`) and whether the head is signed. -/
def start (writer fresh signed : Bool) : Start := { acquire := writer, reset := fresh, dropSig := fresh && signed }

theorem start_acquire (w f s : Bool) : (start w f s).acquire = w := rfl

theorem start_reset (w f s : Bool) : (start w f s).reset = f := rfl

/-- The signature file goes only with a new log over a signed journal: an open that is not fresh never removes a signature. -/
theorem start_dropSig (w f s : Bool) : (start w f s).dropSig = true ↔ f = true ∧ s = true := by
  simp [start]

theorem start_dropSig_reset (w f s : Bool) (h : (start w f s).dropSig = true) : (start w f s).reset = true := by
  have := (start_dropSig w f s).1 h
  simpa [start] using this.1

/-! ## The chain -/

/-- A record's body: the record without its chain hash. -/
def dropChain (j : Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter (fun kv => kv.1 != "c"))
  | other => other

/-- The line for an entry after chain hash `prev` (without its newline), and the new chain hash. -/
def sealOf (hash : String → String) (prev : String) (e : Entry) : String × String :=
  let body := e.toJson
  let c := hash (prev ++ "\n" ++ body.compress)
  ((body.setObjVal! "c" (Json.str c)).compress, c)

theorem sealOf_head (hash : String → String) (prev : String) (e : Entry) :
    (sealOf hash prev e).2 = hash (prev ++ "\n" ++ e.toJson.compress) := rfl

/-- One record, already parsed: its entry and the chain hash after it, or why it is refused (`i` is its number, from 1). -/
def check (hash : String → String) (prev : String) (i : Nat) (j : Json) : Except String (Entry × String) :=
  match j.getObjVal? "c" >>= Json.getStr? with
  | .error _ => .error s!"journal: record {i} has no chain hash"
  | .ok c =>
    if hash (prev ++ "\n" ++ (dropChain j).compress) != c then
      .error s!"journal: chain broken at record {i} (edited, reordered, or missing record)"
    else match Entry.ofJson (dropChain j) with
      | .ok e => .ok (e, c)
      | .error err => .error s!"journal: bad record {i} ({err})"

/-- One line of the log. -/
def readLine (hash : String → String) (prev : String) (i : Nat) (l : String) : Except String (Entry × String) :=
  match Json.parse l with
  | .ok j => check hash prev i j
  | .error err => .error s!"journal: unparseable record {i} ({err})"

theorem readLine_unparseable (hash : String → String) (prev : String) (i : Nat) (l err : String) (h : Json.parse l = .error err) :
    readLine hash prev i l = .error s!"journal: unparseable record {i} ({err})" := by
  simp [readLine, h]

theorem check_nohash (hash : String → String) (prev : String) (i : Nat) (j : Json) (m : String)
    (h : (j.getObjVal? "c" >>= Json.getStr?) = .error m) :
    check hash prev i j = .error s!"journal: record {i} has no chain hash" := by
  simp [check, h]

/-- **A forged record is refused.** A record whose chain hash is not the hash of the previous head and its own body is not read. -/
theorem check_forged (hash : String → String) (prev : String) (i : Nat) (j : Json) (c : String)
    (hc : (j.getObjVal? "c" >>= Json.getStr?) = .ok c) (hne : hash (prev ++ "\n" ++ (dropChain j).compress) ≠ c) :
    check hash prev i j = .error s!"journal: chain broken at record {i} (edited, reordered, or missing record)" := by
  simp [check, hc, hne]

theorem check_bad (hash : String → String) (prev : String) (i : Nat) (j : Json) (c err : String)
    (hc : (j.getObjVal? "c" >>= Json.getStr?) = .ok c) (hh : hash (prev ++ "\n" ++ (dropChain j).compress) = c)
    (he : Entry.ofJson (dropChain j) = .error err) :
    check hash prev i j = .error s!"journal: bad record {i} ({err})" := by
  simp [check, hc, hh, he]

/-- **What a record that passes carries**: the entry is the body's, and the new head is the hash of the previous head and the body: the head binds the whole prefix. -/
theorem check_head (hash : String → String) (prev : String) (i : Nat) (j : Json) (e : Entry) (c : String)
    (h : check hash prev i j = .ok (e, c)) :
    Entry.ofJson (dropChain j) = .ok e ∧ c = hash (prev ++ "\n" ++ (dropChain j).compress) := by
  unfold check at h
  split at h
  · simp at h
  · rename_i c0 hc
    split at h
    · simp at h
    · rename_i hh
      split at h
      · rename_i e0 he
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hh' : hash (prev ++ "\n" ++ (dropChain j).compress) = c0 := by simpa using hh
        exact ⟨he, hh'.symm⟩
      · simp at h

/-- **What the writer wrote is read back**, when the body of the sealed record is the entry's JSON and the record carries its hash: the line `sealOf` makes passes `check`. -/
theorem check_sealed (hash : String → String) (prev : String) (i : Nat) (e : Entry) (j : Json)
    (hd : dropChain j = e.toJson) (hc : (j.getObjVal? "c" >>= Json.getStr?) = .ok (sealOf hash prev e).2) :
    check hash prev i j = .ok (e, (sealOf hash prev e).2) := by
  simp [check, hc, hd, entry_roundtrip, sealOf_head]

/-- The verified log so far: the entries, the chain hash after each (heads[i] after record i + 1), and the head. -/
structure Opened where
  entries : Array Entry
  heads   : Array String
  chain   : String

/-- The fold over the lines: `i` is the number of the next record, `prev` the head before it. -/
def readGo (hash : String → String) : String → Nat → List String → Array Entry → Array String → Except String Opened
  | prev, _, [], es, hs => .ok { entries := es, heads := hs, chain := prev }
  | prev, i, l :: ls, es, hs =>
    match readLine hash prev i l with
    | .ok (e, c) => readGo hash c (i + 1) ls (es.push e) (hs.push c)
    | .error err => .error err

/-- **What a journal holds**: the whole log verified from the genesis hash, or the first refusal. -/
def readAll (hash : String → String) (genesis : String) (lines : List String) : Except String Opened :=
  readGo hash genesis 1 lines #[] #[]

/-- **Each record is checked against the head the one before left**, and the first refusal ends the read. -/
theorem readGo_cons (hash : String → String) (prev : String) (i : Nat) (l : String) (ls : List String) (es : Array Entry) (hs : Array String) :
    readGo hash prev i (l :: ls) es hs =
      (readLine hash prev i l).bind (fun r => readGo hash r.2 (i + 1) ls (es.push r.1) (hs.push r.2)) := by
  rw [readGo.eq_2]
  cases readLine hash prev i l with
  | error err => rfl
  | ok r => obtain ⟨e, c⟩ := r; rfl

theorem readAll_nil (hash : String → String) (genesis : String) :
    readAll hash genesis [] = .ok { entries := #[], heads := #[], chain := genesis } := rfl

/-- **One entry and one head per line**: nothing is dropped, repaired or added. -/
theorem readGo_size (hash : String → String) (ls : List String) :
    ∀ (prev : String) (i : Nat) (es : Array Entry) (hs : Array String) (o : Opened), readGo hash prev i ls es hs = .ok o →
      o.entries.size = es.size + ls.length ∧ o.heads.size = hs.size + ls.length := by
  induction ls with
  | nil =>
    intro prev i es hs o h
    simp only [readGo, Except.ok.injEq] at h
    subst h
    simp
  | cons l ls ih =>
    intro prev i es hs o h
    rw [readGo_cons] at h
    cases hl : readLine hash prev i l with
    | error err => simp [hl, Except.bind] at h
    | ok r =>
      simp only [hl, Except.bind] at h
      have := ih _ _ _ _ o h
      simp only [Array.size_push] at this
      simp only [List.length_cons]
      omega

theorem readAll_size (hash : String → String) (genesis : String) (ls : List String) (o : Opened) (h : readAll hash genesis ls = .ok o) :
    o.entries.size = ls.length ∧ o.heads.size = ls.length := by
  have := readGo_size hash ls genesis 1 #[] #[] o h
  simpa using this

/-! ## The signature -/

/-- The words of the signature verdict that is accepted. -/
def signedNote (n tail : Nat) : String :=
  s!"[journal] signature ok (signed at record {n}{if tail > 0 then s!", {tail} unsigned record(s) follow" else ""})"

/-- **What the signature's verdict means for a journal with `count` records**: a note to print, or a refusal. `required` is whether a signature is demanded. -/
def sigNote (required : Bool) (count : Nat) : Option (Nat × Nat) → Except String (Option String)
  | none => if required && count > 0 then .error "journal has no signature" else .ok none
  | some (n, tail) => .ok (some (signedNote n tail))

theorem sigNote_signed (required : Bool) (count n tail : Nat) : sigNote required count (some (n, tail)) = .ok (some (signedNote n tail)) := rfl

theorem sigNote_unsigned_refused (count : Nat) (h : 0 < count) :
    sigNote true count none = .error "journal has no signature" := by
  simp [sigNote, h]

theorem sigNote_unsigned_ok (required : Bool) (count : Nat) (h : required = false ∨ count = 0) : sigNote required count none = .ok none := by
  rcases h with rfl | rfl <;> simp [sigNote]

/-! ## Parameters, paths, and refusal messages -/

/-- UTF-8 bytes of a string as a byte list (for `VbmJournal` labels and keys). -/
def asciiOf (s : String) : VbmJournal.Bytes := s.toUTF8.toList

theorem asciiOf_length (s : String) : (asciiOf s).length = s.utf8ByteSize := by
  simp [asciiOf, String.toUTF8]

theorem asciiOf_nonempty : asciiOf "lung-journal-v1" ≠ [] := by
  intro h
  have hlen : (asciiOf "lung-journal-v1").length = 0 := by simp [h]
  rw [asciiOf_length] at hlen
  simp at hlen

/-- **Lung's parameters**: the library's JSON-lines journal, its chain starting from `sha256("lung-journal-v1")`. -/
def params : VbmJournal.Params := VbmJournal.Params.jsonl (asciiOf "lung-journal-v1")

/-- The chain's first hash, as hex text. -/
def genesis : String := String.fromUTF8! params.genesis.toByteArray

theorem params_genesis_def : params.genesis = (VbmJournal.Params.jsonl (asciiOf "lung-journal-v1")).genesis := rfl

theorem genesis_def : genesis = String.fromUTF8! params.genesis.toByteArray := rfl

/-- The file the writer's `flock` is taken on. -/
def lockPath (journal : String) : String := journal ++ ".lock"

theorem lockPath_def (journal : String) : lockPath journal = journal ++ ".lock" := rfl

example : lockPath "/tmp/run.journal" = "/tmp/run.journal.lock" := rfl

/-- Another live process holds the journal's lock. -/
def heldMsg (path : String) : String :=
  s!"journal: another live process holds {path} (it is being written; recover only after it has stopped)"

theorem heldMsg_ne_memHeldMsg (path : String) : heldMsg path ≠ "journal: another live writer holds this journal" := by
  intro h
  have hlen := congrArg String.utf8ByteSize h
  simp only [heldMsg, String.utf8ByteSize_append, toString] at hlen
  have h1 : " (it is being written; recover only after it has stopped)".utf8ByteSize = 57 := by decide
  have h2 : "journal: another live writer holds this journal".utf8ByteSize = 47 := by decide
  have h3 : "journal: another live process holds ".utf8ByteSize = 36 := by decide
  omega

/-- A memory journal's writer place is taken. -/
def memHeldMsg : String := "journal: another live writer holds this journal"

theorem memHeldMsg_nonempty : memHeldMsg ≠ "" := by decide

/-- The writer is not live. -/
def notLiveMsg : String :=
  "journal: the writer is not live (an earlier write failed, or this journal was opened to read)"

theorem notLiveMsg_nonempty : notLiveMsg ≠ "" := by decide

/-- A record's body holds a newline. -/
def newlineMsg : String := "journal: a record's body holds a newline"

theorem newlineMsg_nonempty : newlineMsg ≠ "" := by decide

/-- `start` as a triple: `(acquire, reset, dropSig)`. -/
def openPlan (writer fresh signed : Bool) : Bool × Bool × Bool :=
  let s := start writer fresh signed
  (s.acquire, s.reset, s.dropSig)

theorem openPlan_eq (writer fresh signed : Bool) :
    openPlan writer fresh signed = (writer, fresh, fresh && signed) := rfl

theorem openPlan_dropSig_implies_reset (writer fresh signed : Bool)
    (h : (openPlan writer fresh signed).2.2 = true) : (openPlan writer fresh signed).2.1 = true := by
  have h1 := start_dropSig_reset writer fresh signed h
  simpa [openPlan] using h1


/-! ## Opening orchestration (`openM`) -/

/-- Effect ports required to open a journal (`Journal.open` in `Lung.Jnl`). -/
structure OpenPorts (m : Type → Type) where
  acquire : m Unit
  reset   : m Unit
  dropSig : String → m Unit
  loadKey : m String
  recover : Bool → (Nat → VbmJournal.Digest → VbmJournal.Bytes) → VbmJournal.St → m (VbmJournal.St × Option String)
  read    : Bool → (Nat → VbmJournal.Digest → VbmJournal.Bytes) → m (VbmJournal.Read × VbmJournal.Verdict)
  note    : String → m Unit

/-- Result of `openM` on success: the writer state, whether the head is signed, the MAC function, and the decoded entries. -/
structure OpenResult where
  st      : VbmJournal.St
  signed  : Bool
  mac     : Nat → VbmJournal.Digest → VbmJournal.Bytes
  entries : Array LungSpec.Entry

/-- **Open a journal over effect ports**: take the writer's place, reset if fresh, drop any stale signature, load the key if signed,
recover the writer if `writer`, read and verify the chain, decode entries, check the signature verdict, and emit any note. -/
def openM {m : Type → Type} [Monad m] (ports : OpenPorts m)
    (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true) :
    m (Except String OpenResult) := do
  let signed := signPath.isSome
  let plan := start writer fresh signed
  if plan.acquire then ports.acquire
  if plan.reset then ports.reset
  if plan.dropSig then
    if let some sp := signPath then ports.dropSig sp
  let key ← if signed then ports.loadKey else pure ""
  let mac := VbmJournal.macReal (asciiOf key)
  let st0 := (VbmJournal.step params VbmJournal.St.init .takeOver).1
  let recRes ← if writer then ports.recover signed mac st0 else pure (st0, none)
  match recRes.2 with
  | some err => pure (.error err)
  | none =>
    let (r, v) ← ports.read signed mac
    match LungSpec.JournalDrive.decodeFrom 1 r.entries with
    | .error err => pure (.error err)
    | .ok es =>
      match sigNote requireSig es.length (LungSpec.JournalDrive.verdictView v) with
      | .error err => pure (.error err)
      | .ok msg =>
        if writer then msg.forM ports.note
        pure (.ok { st := recRes.1, signed, mac, entries := es.toArray })

/-- **Reader mode never recovers or resets** (when `fresh = false` and `signPath = none`): `openM` only reads with the empty key. -/
theorem openM_readOnly_unsigned {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : OpenPorts m) (requireSig : Bool) :
    openM ports none false false requireSig =
      (do
        let (r, v) ← ports.read false (VbmJournal.macReal (asciiOf ""))
        match LungSpec.JournalDrive.decodeFrom 1 r.entries with
        | .error err => pure (.error err)
        | .ok es =>
          match sigNote requireSig es.length (LungSpec.JournalDrive.verdictView v) with
          | .error err => pure (.error err)
          | .ok _ =>
            let st0 := (VbmJournal.step params VbmJournal.St.init .takeOver).1
            pure (.ok { st := st0, signed := false, mac := VbmJournal.macReal (asciiOf ""), entries := es.toArray })) := by
  simp [openM, start]

/-- **Recovery failure stops `openM` before `read`**. -/
theorem openM_recover_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : OpenPorts m) (signPath : Option String) (fresh requireSig : Bool)
    (st1 : VbmJournal.St) (err : String)
    (hAcq : ports.acquire = pure ())
    (hRes : ports.reset = pure ())
    (hDrop : ∀ sp, ports.dropSig sp = pure ())
    (hKey : ports.loadKey = pure "")
    (hRec : ∀ s mac st0, ports.recover s mac st0 = pure (st1, some err)) :
    openM ports signPath true fresh requireSig = pure (.error err) := by
  unfold openM
  simp [start, hAcq, hRes, hDrop, hKey, hRec]
  cases signPath <;> simp

/-- **Unsigned non-empty journal is refused when `requireSig = true`**. -/
theorem openM_unsigned_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : OpenPorts m) (signPath : Option String) (writer fresh : Bool)
    (r : VbmJournal.Read) (es : List LungSpec.Entry)
    (hAcq : ports.acquire = pure ())
    (hRes : ports.reset = pure ())
    (hDrop : ∀ sp, ports.dropSig sp = pure ())
    (hKey : ports.loadKey = pure "")
    (hRec : ∀ s mac st0, ports.recover s mac st0 = pure (st0, none))
    (hRead : ∀ s mac, ports.read s mac = pure (r, .unsigned))
    (hDec : LungSpec.JournalDrive.decodeFrom 1 r.entries = .ok es)
    (hPos : 0 < es.length) :
    openM ports signPath writer fresh true = pure (.error "journal has no signature") := by
  unfold openM
  simp [start, hAcq, hRes, hDrop, hKey, hRec, hRead, hDec, LungSpec.JournalDrive.verdictView_unsigned,
    sigNote_unsigned_refused es.length hPos]
  cases signPath <;> cases writer <;> simp

/-- **An empty unsigned journal opens cleanly** (even when `requireSig = true`). -/
theorem openM_empty_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : OpenPorts m) (signPath : Option String) (writer fresh requireSig : Bool)
    (r : VbmJournal.Read)
    (hAcq : ports.acquire = pure ())
    (hRes : ports.reset = pure ())
    (hDrop : ∀ sp, ports.dropSig sp = pure ())
    (hKey : ports.loadKey = pure "")
    (hRec : ∀ s mac st0, ports.recover s mac st0 = pure (st0, none))
    (hRead : ∀ s mac, ports.read s mac = pure (r, .unsigned))
    (hEmpty : r.entries = []) :
    (Except.map (·.entries) <$> openM ports signPath writer fresh requireSig) = pure (.ok #[]) := by
  unfold openM
  simp [start, hAcq, hRes, hDrop, hKey, hRec, hRead, hEmpty, LungSpec.JournalDrive.decodeFrom_nil,
    LungSpec.JournalDrive.verdictView_unsigned, sigNote_unsigned_ok requireSig 0 (Or.inr rfl)]
  cases signPath <;> cases writer <;> simp [Except.map]

/-- Non-vacuity: `openM` in `Id` on an empty unsigned journal succeeds with `#[]`. -/
example :
    let ports : OpenPorts Id :=
      { acquire := ()
        reset := ()
        dropSig := fun _ => ()
        loadKey := ""
        recover := fun _ _ st => (st, none)
        read := fun _ _ => ({ entries := [], head := params.genesis, tail := [] }, .unsigned)
        note := fun _ => () }
    (openM ports none true false true).map (·.entries) = .ok #[] := by
  rfl

/-- Non-vacuity: `openM_recover_error` hypothesis holds in `Id`. -/
example :
    let ports : OpenPorts Id :=
      { acquire := ()
        reset := ()
        dropSig := fun _ => ()
        loadKey := ""
        recover := fun _ _ st => (st, some "boom")
        read := fun _ _ => ({ entries := [], head := params.genesis, tail := [] }, .unsigned)
        note := fun _ => () }
    openM ports none true false true = .error "boom" := by
  rfl

end LungSpec.JournalOpen
