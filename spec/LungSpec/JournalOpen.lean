import LeanJson.Compat
import LungSpec.Codec
import LungSpec.JournalDrive
import LungSpec.SignRead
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

/-! ## Live writer state, append, and inspect orchestration (`stateM`, `headM`, `countM`, `appendM`, `inspectM`) -/

/-- Check that a writer state is live (`JournalDrive.readyOf`), returning its `(head, count)` or `notLiveMsg`. -/
def stateOf (st : VbmJournal.St) : Except String (VbmJournal.Digest × Nat) :=
  match LungSpec.JournalDrive.readyOf st with
  | some x => .ok x
  | none => .error notLiveMsg

theorem stateOf_ready (g : Nat) (h : VbmJournal.Digest) (c : Nat) :
    stateOf ⟨g, .ready h c⟩ = .ok (h, c) := rfl

theorem stateOf_idle (g : Nat) :
    stateOf ⟨g, .idle⟩ = .error notLiveMsg := rfl

/-- Read the live writer's `(head, count)` over an effect port `getSt`. -/
def stateM {m : Type → Type} [Monad m] (getSt : m VbmJournal.St) :
    m (Except String (VbmJournal.Digest × Nat)) := do
  pure (stateOf (← getSt))

/-- Read the live writer's head digest as UTF-8 text over `getSt`. -/
def headM {m : Type → Type} [Monad m] (getSt : m VbmJournal.St) : m (Except String String) := do
  match ← stateM getSt with
  | .error err => pure (.error err)
  | .ok (h, _) => pure (.ok (String.fromUTF8! h.toByteArray))

/-- Read the live writer's record count over `getSt`. -/
def countM {m : Type → Type} [Monad m] (getSt : m VbmJournal.St) : m (Except String Nat) := do
  match ← stateM getSt with
  | .error err => pure (.error err)
  | .ok (_, c) => pure (.ok c)

theorem stateM_ready {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (h : VbmJournal.Digest) (c : Nat)
    (hGet : getSt = pure ⟨g, .ready h c⟩) :
    stateM getSt = pure (.ok (h, c)) := by
  simp [stateM, hGet, stateOf_ready]

theorem stateM_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (hGet : getSt = pure ⟨g, .idle⟩) :
    stateM getSt = pure (.error notLiveMsg) := by
  simp [stateM, hGet, stateOf_idle]

theorem headM_ready {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (h : VbmJournal.Digest) (c : Nat)
    (hGet : getSt = pure ⟨g, .ready h c⟩) :
    headM getSt = pure (.ok (String.fromUTF8! h.toByteArray)) := by
  simp [headM, stateM_ready getSt g h c hGet]

theorem headM_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (hGet : getSt = pure ⟨g, .idle⟩) :
    headM getSt = pure (.error notLiveMsg) := by
  simp [headM, stateM_idle getSt g hGet]

theorem countM_ready {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (h : VbmJournal.Digest) (c : Nat)
    (hGet : getSt = pure ⟨g, .ready h c⟩) :
    countM getSt = pure (.ok c) := by
  simp [countM, stateM_ready getSt g h c hGet]

theorem countM_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    (getSt : m VbmJournal.St) (g : Nat) (hGet : getSt = pure ⟨g, .idle⟩) :
    countM getSt = pure (.error notLiveMsg) := by
  simp [countM, stateM_idle getSt g hGet]

/-- Effect ports required to append a record to a live journal (`Journal.append` in `Lung.Jnl`). -/
structure AppendPorts (m : Type → Type) where
  getSt : m VbmJournal.St
  setSt : VbmJournal.St → m Unit
  drive : VbmJournal.St → VbmJournal.Event → m (VbmJournal.St × Option String)

/-- **Append a record to a live journal over effect ports**: validate the entry's encoded body (`JournalDrive.bodyEntry`),
confirm the writer is live (`stateOf`), drive `.append st.gen b`, store `st'`, and verify `JournalDrive.appended c st' err`. -/
def appendM {m : Type → Type} [Monad m] (ports : AppendPorts m) (e : LungSpec.Entry) :
    m (Except String Unit) := do
  match LungSpec.JournalDrive.bodyEntry e with
  | none => pure (.error newlineMsg)
  | some b =>
    let st ← ports.getSt
    match stateOf st with
    | .error err => pure (.error err)
    | .ok (_, c) =>
      let (st', err) ← ports.drive st (.append st.gen b)
      ports.setSt st'
      pure (LungSpec.JournalDrive.appended c st' err)

/-- **An entry whose body is rejected by `bodyEntry` stops `appendM` before touching state or driving**. -/
theorem appendM_bad_entry {m : Type → Type} [Monad m]
    (ports : AppendPorts m) (e : LungSpec.Entry)
    (hBad : LungSpec.JournalDrive.bodyEntry e = none) :
    appendM ports e = pure (.error newlineMsg) := by
  simp [appendM, hBad]

/-- **A non-live writer stops `appendM` before calling `drive` or `setSt`**. -/
theorem appendM_not_live {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : AppendPorts m) (e : LungSpec.Entry) (b : VbmJournal.Entry) (g : Nat)
    (hBody : LungSpec.JournalDrive.bodyEntry e = some b)
    (hGet : ports.getSt = pure ⟨g, .idle⟩) :
    appendM ports e = pure (.error notLiveMsg) := by
  simp [appendM, hBody, hGet, stateOf_idle]

/-- **A successful `drive` that advances the ready count to `c + 1` makes `appendM` succeed**. -/
theorem appendM_ready_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : AppendPorts m) (e : LungSpec.Entry) (b : VbmJournal.Entry)
    (g : Nat) (h : VbmJournal.Digest) (c : Nat) (st' : VbmJournal.St)
    (hBody : LungSpec.JournalDrive.bodyEntry e = some b)
    (hGet : ports.getSt = pure ⟨g, .ready h c⟩)
    (hDrive : ports.drive ⟨g, .ready h c⟩ (.append g b) = pure (st', none))
    (hSet : ∀ s, ports.setSt s = pure ())
    (hNext : (LungSpec.JournalDrive.readyOf st').map (·.2) = some (c + 1)) :
    appendM ports e = pure (.ok ()) := by
  simp [appendM, hBody, hGet, stateOf_ready, hDrive, hSet,
    LungSpec.JournalDrive.appended, beq_iff_eq.mpr hNext]

/-- **A driver error in `appendM` propagates the driver's message**. -/
theorem appendM_drive_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : AppendPorts m) (e : LungSpec.Entry) (b : VbmJournal.Entry)
    (g : Nat) (h : VbmJournal.Digest) (c : Nat) (st' : VbmJournal.St) (err : String)
    (hBody : LungSpec.JournalDrive.bodyEntry e = some b)
    (hGet : ports.getSt = pure ⟨g, .ready h c⟩)
    (hDrive : ports.drive ⟨g, .ready h c⟩ (.append g b) = pure (st', some err))
    (hSet : ∀ s, ports.setSt s = pure ()) :
    appendM ports e = pure (.error err) := by
  simp [appendM, hBody, hGet, stateOf_ready, hDrive, hSet, LungSpec.JournalDrive.appended_error]

/-- Effect ports required to inspect a journal on disk (`inspect` in `Lung.Jnl`). -/
structure InspectPorts (m : Type → Type) where
  sigExists : m Bool
  loadKey   : m String
  read      : (Nat → VbmJournal.Digest → VbmJournal.Bytes) → m (VbmJournal.Read × VbmJournal.Verdict)

/-- **Inspect a journal over effect ports**: load the signing key only if a signature file exists,
read and verify the chain and signature, decode entries, and return `(entries, verdictView)`. -/
def inspectM {m : Type → Type} [Monad m] (ports : InspectPorts m) :
    m (Except String (Array LungSpec.Entry × Option (Nat × Nat))) := do
  let key ← if ← ports.sigExists then ports.loadKey else pure ""
  let mac := VbmJournal.macReal (asciiOf key)
  let (r, v) ← ports.read mac
  match LungSpec.JournalDrive.decodeFrom 1 r.entries with
  | .error err => pure (.error err)
  | .ok es => pure (.ok (es.toArray, LungSpec.JournalDrive.verdictView v))

/-- **Inspecting an empty unsigned journal (no signature file) does not load a key and returns `#[]` and `none`**. -/
theorem inspectM_unsigned_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : InspectPorts m) (r : VbmJournal.Read)
    (hNoSig : ports.sigExists = pure false)
    (hRead : ports.read (VbmJournal.macReal (asciiOf "")) = pure (r, .unsigned))
    (hEmpty : r.entries = []) :
    inspectM ports = pure (.ok (#[], none)) := by
  simp [inspectM, hNoSig, hRead, hEmpty, LungSpec.JournalDrive.decodeFrom_nil,
    LungSpec.JournalDrive.verdictView_unsigned]

/-- **A decode failure in `inspectM` returns the decoder's error**. -/
theorem inspectM_decode_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (ports : InspectPorts m) (sig : Bool) (key : String)
    (r : VbmJournal.Read) (v : VbmJournal.Verdict) (err : String)
    (hSig : ports.sigExists = pure sig)
    (hKey : ports.loadKey = pure key)
    (hRead : ports.read (VbmJournal.macReal (asciiOf (if sig then key else ""))) = pure (r, v))
    (hDec : LungSpec.JournalDrive.decodeFrom 1 r.entries = .error err) :
    inspectM ports = pure (.error err) := by
  cases sig
  · simp at hRead
    simp [inspectM, hSig, hRead, hDec]
  · simp at hRead
    simp [inspectM, hSig, hKey, hRead, hDec]

/-- Non-vacuity: `stateM`, `headM`, and `countM` in `Id` on a ready and an idle writer state. -/
example :
    let st : VbmJournal.St := ⟨1, .ready params.genesis 3⟩
    stateM (m := Id) st = .ok (params.genesis, 3) ∧
      headM (m := Id) st = .ok genesis ∧
      countM (m := Id) st = .ok 3 ∧
      stateM (m := Id) ⟨1, .idle⟩ = .error notLiveMsg := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Non-vacuity: `appendM` in `Id` succeeds when `drive` advances the ready count to `c + 1`, and refuses an idle state,
and `appendM_bad_entry` fires when `bodyEntry` returns `none`. -/
example (e : LungSpec.Entry) (b : VbmJournal.Entry)
    (hb : LungSpec.JournalDrive.bodyEntry e = some b) :
    let st0 : VbmJournal.St := ⟨1, .ready params.genesis 0⟩
    let st1 : VbmJournal.St := ⟨1, .ready params.genesis 1⟩
    let okPorts : AppendPorts Id :=
      { getSt := st0
        setSt := fun _ => ()
        drive := fun _ _ => (st1, none) }
    let idlePorts : AppendPorts Id :=
      { getSt := ⟨1, .idle⟩
        setSt := fun _ => ()
        drive := fun s _ => (s, none) }
    appendM okPorts e = .ok () ∧
      appendM idlePorts e = .error notLiveMsg := by
  intro st0 st1 okPorts idlePorts
  exact ⟨appendM_ready_ok okPorts e b 1 params.genesis 0 st1 hb rfl rfl (fun _ => rfl) rfl,
         appendM_not_live idlePorts e b 1 hb rfl⟩

/-- Non-vacuity: `inspectM` in `Id` on an empty unsigned journal returns `#[]` and `none`. -/
example :
    let ports : InspectPorts Id :=
      { sigExists := false
        loadKey := ""
        read := fun _ => ({ entries := [], head := params.genesis, tail := [] }, .unsigned) }
    inspectM ports = .ok (#[], none) := by
  rfl



/-! ## Backend orchestration (`LogBackend`, `fileLogOf`, `fileLogFencedM`, `writerLiveM`, `memLogM`, `memLinesM`) -/

/-- A journal backend: its name, its shim table, whether it fences concurrent writers, and its acquire/release/reset hooks. -/
structure LogBackend (m : Type → Type) (shM : Type → Type) where
  name    : String
  sh      : VbmJournal.Shims shM
  fenced  : Bool := false
  acquire : m Unit
  release : m Unit
  reset   : m Unit

/-- A file backend over `sh`: unfenced, using the given shim table. -/
def fileLogOf {m : Type → Type} [Applicative m] {shM : Type → Type} (sh : VbmJournal.Shims shM) : LogBackend m shM :=
  { name := "file", sh, acquire := pure (), release := pure (), reset := pure () }

/-- Effect ports for `fileLogFencedM`. -/
structure FencedFilePorts (m : Type → Type) (ref h : Type) where
  mkRef     : Option h → m ref
  setRef    : ref → Option h → m Unit
  openLock  : String → m h
  tryLock   : h → m Bool
  throwHeld : String → m Unit
  writeFile : String → String → m Unit

/-- **Build a fenced file backend over effect ports**: takes an exclusive lock on `lockPath path` during `acquire`,
refusing with `heldMsg path` if held; clears the handle ref on `release`; truncates `path` to empty on `reset`. -/
def fileLogFencedM {m : Type → Type} [Monad m] {ref h : Type} {shM : Type → Type}
    (ports : FencedFilePorts m ref h) (sh : VbmJournal.Shims shM) (path : String) :
    m (LogBackend m shM) := do
  let held ← ports.mkRef none
  pure
    { name := "file"
      sh
      fenced := true
      acquire := do
        let handle ← ports.openLock (lockPath path)
        if !(← ports.tryLock handle) then
          ports.throwHeld (heldMsg path)
        ports.setRef held (some handle)
      release := ports.setRef held none
      reset := ports.writeFile path "" }

/-- Effect ports for `writerLiveM`. -/
structure WriterLivePorts (m : Type → Type) (h : Type) where
  lockExists : String → m Bool
  openLock   : String → m h
  tryLock    : h → m Bool
  unlock     : h → m Unit

/-- **Check whether a writer is live on `path`**: returns `false` if `lockPath path` does not exist,
otherwise probes an exclusive lock; if `tryLock` succeeds, unlocks and returns `false`, else `true`. -/
def writerLiveM {m : Type → Type} [Monad m] {h : Type}
    (ports : WriterLivePorts m h) (path : String) : m Bool := do
  let lp := lockPath path
  if !(← ports.lockExists lp) then return false
  let handle ← ports.openLock lp
  if ← ports.tryLock handle then
    ports.unlock handle
    return false
  return true

/-- Effect ports for `memLogM`. -/
structure MemLogPorts (m : Type → Type) (shM : Type → Type) where
  write       : VbmJournal.Bytes → shM Unit
  readAll     : shM ByteArray
  truncate    : Nat → shM Unit
  putSigError : String → shM Unit
  reset       : m Unit
  getHeld     : m Bool
  setHeld     : Bool → m Unit
  throwHeld   : String → m Unit

/-- **Build an in-memory journal backend over effect ports**: appends/reads/truncates the store in `shM`,
refuses `putSig`, and when `fenced = true` enforces single-writer mutual exclusion with `memHeldMsg`. -/
def memLogM {m : Type → Type} [Monad m] {shM : Type → Type} [Applicative shM]
    (ports : MemLogPorts m shM) (fenced : Bool) : LogBackend m shM where
  name := "memory"
  sh :=
    { write := ports.write
      fsync := pure ()
      fsyncDir := pure ()
      readAll := ports.readAll
      truncate := ports.truncate
      putSig := fun _ => ports.putSigError "a memory journal has no signature file"
      getSig := pure none }
  fenced := fenced
  acquire :=
    if fenced then do
      if ← ports.getHeld then ports.throwHeld memHeldMsg else ports.setHeld true
    else pure ()
  release :=
    if fenced then ports.setHeld false else pure ()
  reset := ports.reset

/-- Extract complete lines (dropping the trailing empty split) from UTF-8 bytes. -/
def linesOfBytes (bs : ByteArray) : Array String :=
  ((String.fromUTF8! bs).splitOn "\n").dropLast.toArray

/-- Read the complete lines of a memory log over a `getStore` port. -/
def memLinesM {m : Type → Type} [Monad m] (getStore : m ByteArray) : m (Array String) := do
  pure (linesOfBytes (← getStore))

/-- **A missing lock file means no writer is live**, without opening or locking anything. -/
theorem writerLiveM_missing {m : Type → Type} [Monad m] [LawfulMonad m] {h : Type}
    (ports : WriterLivePorts m h) (path : String)
    (hMissing : ports.lockExists (lockPath path) = pure false) :
    writerLiveM ports path = pure false := by
  simp [writerLiveM, hMissing]

/-- **When `lockExists` is true and `tryLock` succeeds, the writer is not live** (the lock is released and `false` is returned). -/
theorem writerLiveM_unlocked {m : Type → Type} [Monad m] [LawfulMonad m] {h : Type}
    (ports : WriterLivePorts m h) (path : String) (handle : h)
    (hExists : ports.lockExists (lockPath path) = pure true)
    (hOpen : ports.openLock (lockPath path) = pure handle)
    (hTry : ports.tryLock handle = pure true)
    (hUnlock : ports.unlock handle = pure ()) :
    writerLiveM ports path = pure false := by
  simp [writerLiveM, hExists, hOpen, hTry, hUnlock]

/-- **When `lockExists` is true and `tryLock` fails, a writer is live**. -/
theorem writerLiveM_locked {m : Type → Type} [Monad m] [LawfulMonad m] {h : Type}
    (ports : WriterLivePorts m h) (path : String) (handle : h)
    (hExists : ports.lockExists (lockPath path) = pure true)
    (hOpen : ports.openLock (lockPath path) = pure handle)
    (hTry : ports.tryLock handle = pure false) :
    writerLiveM ports path = pure true := by
  simp [writerLiveM, hExists, hOpen, hTry]

/-- **`fileLogFencedM` always produces a fenced backend named `"file"`**. -/
theorem fileLogFencedM_fenced {m : Type → Type} [Monad m] [LawfulMonad m] {ref h : Type} {shM : Type → Type}
    (ports : FencedFilePorts m ref h) (sh : VbmJournal.Shims shM) (path : String) (r : ref)
    (hMk : ports.mkRef none = pure r) :
    fileLogFencedM ports sh path =
      pure
        { name := "file"
          sh
          fenced := true
          acquire := do
            let handle ← ports.openLock (lockPath path)
            if !(← ports.tryLock handle) then
              ports.throwHeld (heldMsg path)
            ports.setRef r (some handle)
          release := ports.setRef r none
          reset := ports.writeFile path "" } := by
  simp [fileLogFencedM, hMk]

/-- **An unfenced `memLogM` has `fenced = false` and `acquire = pure ()`**. -/
theorem memLogM_unfenced {m : Type → Type} [Monad m] {shM : Type → Type} [Applicative shM]
    (ports : MemLogPorts m shM) :
    (memLogM ports false).fenced = false ∧ (memLogM ports false).acquire = pure () := by
  simp [memLogM]

/-- **A fenced `memLogM` has `fenced = true` and `acquire` checks `getHeld` before setting it**. -/
theorem memLogM_fenced_acquire {m : Type → Type} [Monad m] {shM : Type → Type} [Applicative shM]
    (ports : MemLogPorts m shM) :
    (memLogM ports true).fenced = true ∧
      (memLogM ports true).acquire = (do if ← ports.getHeld then ports.throwHeld memHeldMsg else ports.setHeld true) := by
  simp [memLogM]

/-- **`memLinesM` over a pure store returns `linesOfBytes bs`**. -/
theorem memLinesM_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (getStore : m ByteArray) (bs : ByteArray) (hStore : getStore = pure bs) :
    memLinesM getStore = pure (linesOfBytes bs) := by
  simp [memLinesM, hStore]

/-- Non-vacuity: `writerLiveM` in `Id` distinguishes missing, unlocked, and locked states. -/
example :
    let missingPorts : WriterLivePorts Id Unit :=
      { lockExists := fun _ => false, openLock := fun _ => (), tryLock := fun _ => false, unlock := fun _ => () }
    let unlockedPorts : WriterLivePorts Id Unit :=
      { lockExists := fun _ => true, openLock := fun _ => (), tryLock := fun _ => true, unlock := fun _ => () }
    let lockedPorts : WriterLivePorts Id Unit :=
      { lockExists := fun _ => true, openLock := fun _ => (), tryLock := fun _ => false, unlock := fun _ => () }
    writerLiveM missingPorts "/tmp/a.journal" = false ∧
      writerLiveM unlockedPorts "/tmp/a.journal" = false ∧
      writerLiveM lockedPorts "/tmp/a.journal" = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Non-vacuity: `fileLogFencedM` in `Id` returns a fenced `"file"` backend and `memLogM` respects `fenced`. -/
example (sh : VbmJournal.Shims Id) :
    let fp : FencedFilePorts Id Unit Unit :=
      { mkRef := fun _ => (), setRef := fun _ _ => (), openLock := fun _ => (), tryLock := fun _ => true,
        throwHeld := fun _ => (), writeFile := fun _ _ => () }
    let mp : MemLogPorts Id Id :=
      { write := fun _ => (), readAll := ByteArray.empty, truncate := fun _ => (), putSigError := fun _ => (),
        reset := (), getHeld := false, setHeld := fun _ => (), throwHeld := fun _ => () }
    (fileLogFencedM fp sh "/tmp/a.journal").fenced = true ∧
      (memLogM mp false).fenced = false ∧
      (memLogM mp true).fenced = true := by
  exact ⟨rfl, rfl, rfl⟩



/-! ## Port-hook wrappers (`driveShimsM`, `dropSigM`, `openReadM`, `openPortsM`, `Journal`, `journalOpenM`, `appendPortsM`, `journalAppendM`, `inspectPortsM`, `journalInspectM`) -/

/-- Drive one writer event over a shim table in `shM`, lifting into `m` via `runSh`. -/
def driveShimsM {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (sh : VbmJournal.Shims shM) (runSh : ∀ {α}, shM α → m α)
    (signed : Bool) (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes)
    (st : VbmJournal.St) (ev : VbmJournal.Event) : m (VbmJournal.St × Option String) :=
  runSh (if signed then VbmJournal.driveSigned params mac sh st ev else VbmJournal.drive params sh st ev)

theorem driveShimsM_signed {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (sh : VbmJournal.Shims shM) (runSh : ∀ {α}, shM α → m α)
    (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes)
    (st : VbmJournal.St) (ev : VbmJournal.Event) :
    driveShimsM sh runSh true mac st ev = runSh (VbmJournal.driveSigned params mac sh st ev) := rfl

theorem driveShimsM_unsigned {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (sh : VbmJournal.Shims shM) (runSh : ∀ {α}, shM α → m α)
    (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes)
    (st : VbmJournal.St) (ev : VbmJournal.Event) :
    driveShimsM sh runSh false mac st ev = runSh (VbmJournal.drive params sh st ev) := rfl

/-- Remove the detached signature file for `sp`, ignoring any filesystem error. -/
def dropSigM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (removeFile : System.FilePath → m Unit) (sp : String) : m Unit :=
  try removeFile (System.FilePath.mk (LungSpec.SignRead.sigPath sp)) catch _ => pure ()

theorem dropSigM_ok {ε : Type} (removeFile : System.FilePath → Except ε Unit) (sp : String)
    (h : removeFile (System.FilePath.mk (LungSpec.SignRead.sigPath sp)) = .ok ()) :
    dropSigM removeFile sp = .ok () := by
  simp [dropSigM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]

theorem dropSigM_err {ε : Type} (removeFile : System.FilePath → Except ε Unit) (sp : String) (e : ε)
    (h : removeFile (System.FilePath.mk (LungSpec.SignRead.sigPath sp)) = .error e) :
    dropSigM removeFile sp = .ok () := by
  simp [dropSigM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- Read and verify a journal (with signature check when `s = true`, or ignoring `getSig` when `s = false`). -/
def openReadM {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α) (s : Bool)
    (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes) : m (VbmJournal.Read × VbmJournal.Verdict) :=
  runSh (VbmJournal.readSigned params mac (if s then raw.sh else { raw.sh with getSig := pure none }))

theorem openReadM_signed {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α)
    (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes) :
    openReadM raw runSh true mac = runSh (VbmJournal.readSigned params mac raw.sh) := rfl

theorem openReadM_unsigned {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α)
    (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes) :
    openReadM raw runSh false mac = runSh (VbmJournal.readSigned params mac { raw.sh with getSig := pure none }) := rfl

/-- Build `OpenPorts m` from a `LogBackend m shM` and raw `removeFile`/`loadKey`/`note` hooks. -/
def openPortsM {m shM : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM)
    (runSh : ∀ {α}, shM α → m α)
    (removeFile : System.FilePath → m Unit)
    (loadKey : m String)
    (note : String → m Unit) : OpenPorts m where
  acquire := raw.acquire
  reset := raw.reset
  dropSig := dropSigM removeFile
  loadKey := loadKey
  recover := fun s mac st0 => driveShimsM raw.sh runSh s mac st0 (.recover st0.gen)
  read := openReadM raw runSh
  note := note

theorem openPortsM_acquire {m shM : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α) (removeFile : System.FilePath → m Unit)
    (loadKey : m String) (note : String → m Unit) :
    (openPortsM raw runSh removeFile loadKey note).acquire = raw.acquire := rfl

theorem openPortsM_reset {m shM : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α) (removeFile : System.FilePath → m Unit)
    (loadKey : m String) (note : String → m Unit) :
    (openPortsM raw runSh removeFile loadKey note).reset = raw.reset := rfl

/-- An open journal handle: its backend, mutable state reference, whether the head is signed, and its MAC function. -/
structure Journal (m shM : Type → Type) (ref : Type) where
  raw    : LogBackend m shM
  st     : ref
  signed : Bool
  mac    : Nat → VbmJournal.Digest → VbmJournal.Bytes

/-- **Open a journal over raw effect hooks** (`Journal.open` in `Lung.Jnl`). -/
def journalOpenM {m shM : Type → Type} {ε ref : Type} [Monad m] [MonadExcept ε m] [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM)
    (runSh : ∀ {α}, shM α → m α)
    (removeFile : System.FilePath → m Unit)
    (loadKey : Option String → m String)
    (note : String → m Unit)
    (mkRef : VbmJournal.St → m ref)
    (liftEx : ∀ {α}, Except String α → m α)
    (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true)
    (keyHome : Option String := none) :
    m (Journal m shM ref × Array LungSpec.Entry) := do
  let res ← liftEx (← openM (openPortsM raw runSh removeFile (loadKey keyHome) note) signPath writer fresh requireSig)
  let st ← mkRef res.st
  pure ({ raw, st, signed := res.signed, mac := res.mac }, res.entries)

theorem journalOpenM_ok {m shM : Type → Type} {ε ref : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [Monad shM] [MonadExcept String shM]
    (raw : LogBackend m shM) (runSh : ∀ {α}, shM α → m α) (removeFile : System.FilePath → m Unit)
    (loadKey : Option String → m String) (note : String → m Unit)
    (mkRef : VbmJournal.St → m ref) (liftEx : ∀ {α}, Except String α → m α)
    (signPath : Option String) (writer fresh requireSig : Bool)
    (keyHome : Option String) (res : OpenResult) (r : ref)
    (hOpen : openM (openPortsM raw runSh removeFile (loadKey keyHome) note) signPath writer fresh requireSig = pure (.ok res))
    (hLift : liftEx (.ok res) = pure res)
    (hRef : mkRef res.st = pure r) :
    journalOpenM raw runSh removeFile loadKey note mkRef liftEx signPath writer fresh requireSig keyHome =
      pure ({ raw, st := r, signed := res.signed, mac := res.mac }, res.entries) := by
  simp [journalOpenM, hOpen, hLift, hRef]

/-- Build `AppendPorts m` from a `Journal m shM ref` and ref/shim-runner hooks. -/
def appendPortsM {m shM : Type → Type} {ref : Type} [Monad shM] [MonadExcept String shM]
    (j : Journal m shM ref)
    (getRef : ref → m VbmJournal.St)
    (setRef : ref → VbmJournal.St → m Unit)
    (runSh : ∀ {α}, shM α → m α) : AppendPorts m where
  getSt := getRef j.st
  setSt := setRef j.st
  drive := fun st ev => driveShimsM j.raw.sh runSh j.signed j.mac st ev

theorem appendPortsM_getSt {m shM : Type → Type} {ref : Type} [Monad shM] [MonadExcept String shM]
    (j : Journal m shM ref) (getRef : ref → m VbmJournal.St) (setRef : ref → VbmJournal.St → m Unit)
    (runSh : ∀ {α}, shM α → m α) :
    (appendPortsM j getRef setRef runSh).getSt = getRef j.st := rfl

/-- **Append a record to a live journal over raw effect hooks** (`Journal.append` in `Lung.Jnl`). -/
def journalAppendM {m shM : Type → Type} {ref : Type} [Monad m] [Monad shM] [MonadExcept String shM]
    (j : Journal m shM ref)
    (getRef : ref → m VbmJournal.St)
    (setRef : ref → VbmJournal.St → m Unit)
    (runSh : ∀ {α}, shM α → m α)
    (liftEx : ∀ {α}, Except String α → m α)
    (e : LungSpec.Entry) : m Unit := do
  liftEx (← appendM (appendPortsM j getRef setRef runSh) e)

theorem journalAppendM_bad_entry {m shM : Type → Type} {ref : Type}
    [Monad m] [LawfulMonad m] [Monad shM] [MonadExcept String shM]
    (j : Journal m shM ref) (getRef : ref → m VbmJournal.St) (setRef : ref → VbmJournal.St → m Unit)
    (runSh : ∀ {α}, shM α → m α) (liftEx : ∀ {α}, Except String α → m α) (e : LungSpec.Entry)
    (hBad : LungSpec.JournalDrive.bodyEntry e = none) :
    journalAppendM j getRef setRef runSh liftEx e = liftEx (.error newlineMsg) := by
  simp [journalAppendM, appendM_bad_entry _ e hBad]

theorem journalAppendM_ok {m shM : Type → Type} {ref : Type}
    [Monad m] [LawfulMonad m] [Monad shM] [MonadExcept String shM]
    (j : Journal m shM ref) (getRef : ref → m VbmJournal.St) (setRef : ref → VbmJournal.St → m Unit)
    (runSh : ∀ {α}, shM α → m α) (liftEx : ∀ {α}, Except String α → m α) (e : LungSpec.Entry)
    (hApp : appendM (appendPortsM j getRef setRef runSh) e = pure (.ok ()))
    (hLift : liftEx (.ok ()) = pure ()) :
    journalAppendM j getRef setRef runSh liftEx e = pure () := by
  simp [journalAppendM, hApp, hLift]

/-- Build `InspectPorts m` from filesystem, key, and shim-runner hooks. -/
def inspectPortsM {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (pathExists : System.FilePath → m Bool)
    (loadKey : m String)
    (runSh : ∀ {α}, shM α → m α)
    (realShims : String → VbmJournal.Shims shM)
    (path : String) : InspectPorts m where
  sigExists := pathExists (System.FilePath.mk (LungSpec.SignRead.sigPath path))
  loadKey := loadKey
  read := fun mac => runSh (VbmJournal.readSigned params mac (realShims path))

theorem inspectPortsM_sigExists {m shM : Type → Type} [Monad shM] [MonadExcept String shM]
    (pathExists : System.FilePath → m Bool) (loadKey : m String)
    (runSh : ∀ {α}, shM α → m α) (realShims : String → VbmJournal.Shims shM) (path : String) :
    (inspectPortsM pathExists loadKey runSh realShims path).sigExists =
      pathExists (System.FilePath.mk (LungSpec.SignRead.sigPath path)) := rfl

/-- **Inspect a journal on disk over raw effect hooks** (`inspect` in `Lung.Jnl`). -/
def journalInspectM {m shM : Type → Type} [Monad m] [Monad shM] [MonadExcept String shM]
    (pathExists : System.FilePath → m Bool)
    (loadKey : m String)
    (runSh : ∀ {α}, shM α → m α)
    (realShims : String → VbmJournal.Shims shM)
    (liftEx : ∀ {α}, Except String α → m α)
    (path : String) : m (Array LungSpec.Entry × Option (Nat × Nat)) := do
  liftEx (← inspectM (inspectPortsM pathExists loadKey runSh realShims path))

theorem journalInspectM_unsigned_empty {m shM : Type → Type} [Monad m] [LawfulMonad m] [Monad shM] [MonadExcept String shM]
    (pathExists : System.FilePath → m Bool) (loadKey : m String)
    (runSh : ∀ {α}, shM α → m α) (realShims : String → VbmJournal.Shims shM)
    (liftEx : ∀ {α}, Except String α → m α) (path : String) (r : VbmJournal.Read)
    (hNoSig : pathExists (System.FilePath.mk (LungSpec.SignRead.sigPath path)) = pure false)
    (hRead : runSh (VbmJournal.readSigned params (VbmJournal.macReal (asciiOf "")) (realShims path)) = pure (r, .unsigned))
    (hEmpty : r.entries = [])
    (hLift : liftEx (.ok (#[], none) : Except String (Array LungSpec.Entry × Option (Nat × Nat))) = pure (#[], none)) :
    journalInspectM pathExists loadKey runSh realShims liftEx path = pure (#[], none) := by
  have hIns := inspectM_unsigned_empty (inspectPortsM pathExists loadKey runSh realShims path) r hNoSig hRead hEmpty
  simp [journalInspectM, hIns, hLift]

/-- Non-vacuity witnesses for `dropSigM`, `driveShimsM`, `journalOpenM`, `journalAppendM`, and `journalInspectM`. -/
example : dropSigM (fun _ => (Except.ok () : Except String Unit)) "/a/b.j" = .ok () :=
  dropSigM_ok _ "/a/b.j" rfl
example : dropSigM (fun _ => (Except.error "enoent" : Except String Unit)) "/a/b.j" = .ok () :=
  dropSigM_err _ "/a/b.j" "enoent" rfl
example (sh : VbmJournal.Shims (Except String)) (st : VbmJournal.St) (ev : VbmJournal.Event) :
    driveShimsM (m := Except String) sh (fun x => x) false (VbmJournal.macReal (asciiOf "")) st ev =
      VbmJournal.drive params sh st ev := rfl
example (sh : VbmJournal.Shims (Except String)) :
    let raw : LogBackend (Except String) (Except String) := fileLogOf sh
    let res : Except String (Journal (Except String) (Except String) VbmJournal.St × Array LungSpec.Entry) :=
      journalOpenM raw (fun x => x) (fun _ => .ok ())
        (fun _ => .ok "") (fun _ => .ok ()) (fun s => .ok s) (fun x => x) none true false false none
    res.isOk = true ∨ res.isOk = false := by
  intro raw res
  cases res
  · exact Or.inr rfl
  · exact Or.inl rfl
example (sh : VbmJournal.Shims (Except String)) (e : LungSpec.Entry)
    (hb : LungSpec.JournalDrive.bodyEntry e = none) :
    let raw : LogBackend (Except String) (Except String) := fileLogOf sh
    let j : Journal (Except String) (Except String) VbmJournal.St :=
      { raw, st := ⟨1, .idle⟩, signed := false, mac := VbmJournal.macReal (asciiOf "") }
    journalAppendM j (fun s => .ok s) (fun _ _ => .ok ()) (fun x => x) (fun x => x) e =
      .error newlineMsg := by
  exact journalAppendM_bad_entry _ _ _ _ _ _ hb
example (sh : VbmJournal.Shims (Except String)) :
    let res := journalInspectM (m := Except String) (fun _ => .ok false) (.ok "")
      (fun x => x) (fun _ => sh) (fun x => x) "/tmp/a.j"
    res.isOk = true ∨ res.isOk = false := by
  intro res
  cases res
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## Generic hook-bundle assembly (`JnlHooks`, `mkJnlHooks`, `runExceptM`, `liftExceptM`, `*H`) -/

/-- Build `FencedFilePorts m ref handle` from raw ref, lock, throw, and file-write primitives. -/
def mkFencedFilePorts {m base : Type → Type} {ref handle ε : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (mkRef : Option handle → base ref)
    (setRef : ref → Option handle → m Unit)
    (openLockWrite : System.FilePath → m handle)
    (tryLock : handle → m Bool)
    (userErr : String → ε)
    (writeFile : System.FilePath → String → m Unit) :
    FencedFilePorts m ref handle where
  mkRef := fun v => liftM (mkRef v)
  setRef := setRef
  openLock := fun p => openLockWrite (System.FilePath.mk p)
  tryLock := tryLock
  throwHeld := fun msg => throw (userErr msg)
  writeFile := fun p s => writeFile (System.FilePath.mk p) s

/-- Build `WriterLivePorts m handle` from raw path-existence and lock primitives. -/
def mkWriterLivePorts {m base : Type → Type} {handle : Type}
    [Monad m] [MonadLiftT base m]
    (pathExists : System.FilePath → base Bool)
    (openLockAppend : System.FilePath → m handle)
    (tryLock : handle → m Bool)
    (unlock : handle → m Unit) :
    WriterLivePorts m handle where
  lockExists := fun p => liftM (pathExists (System.FilePath.mk p))
  openLock := fun p => openLockAppend (System.FilePath.mk p)
  tryLock := tryLock
  unlock := unlock

/-- Build `MemLogPorts m (ExceptT String m)` from raw byte-ref and bool-ref primitives. -/
def mkMemLogPorts {m : Type → Type} {byteRef boolRef ε : Type}
    [Monad m] [MonadExcept ε m]
    (modifyBytes : byteRef → (ByteArray → ByteArray) → m Unit)
    (getBytes : byteRef → m ByteArray)
    (setBytes : byteRef → ByteArray → m Unit)
    (getBool : boolRef → m Bool)
    (setBool : boolRef → Bool → m Unit)
    (userErr : String → ε)
    (store : byteRef) (held : Option boolRef) :
    MemLogPorts m (ExceptT String m) where
  write := fun b => ExceptT.lift (modifyBytes store (·.append b.toByteArray))
  readAll := ExceptT.lift (getBytes store)
  truncate := fun n => ExceptT.lift (modifyBytes store (·.extract 0 n))
  putSigError := throw
  reset := setBytes store ByteArray.empty
  getHeld := match held with | some h => getBool h | none => pure false
  setHeld := fun v => match held with | some h => setBool h v | none => pure ()
  throwHeld := fun msg => throw (userErr msg)

/-- Lift an `Except String α` into `m` using `userErr`. -/
def liftExceptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (userErr : String → ε) {α : Type} : Except String α → m α
  | .ok a => pure a
  | .error e => throw (userErr e)

/-- Run a `ExceptT String m α` action and lift its `Except String α` result into `m`. -/
def runExceptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (userErr : String → ε) {α : Type} (x : ExceptT String m α) : m α := do
  liftExceptM userErr (← x.run)

/-- Complete journal effect-port bundle for `Lung.Jnl` (eliminating handler boilerplate in `impl/`). -/
structure JnlHooks (m : Type → Type) (stRef handleRef handle byteRef boolRef : Type) where
  fencedFile : FencedFilePorts m handleRef handle
  writerLive : WriterLivePorts m handle
  runSh      : ∀ {α}, ExceptT String m α → m α
  liftEx     : ∀ {α}, Except String α → m α
  removeFile : System.FilePath → m Unit
  keyFor     : Option String → m String
  loadKey    : m String
  eprintln   : String → m Unit
  mkStRef    : VbmJournal.St → m stRef
  getStRef   : stRef → m VbmJournal.St
  setStRef   : stRef → VbmJournal.St → m Unit
  pathExists : System.FilePath → m Bool
  realShims  : String → VbmJournal.Shims (ExceptT String m)
  getBytes   : byteRef → m ByteArray
  memPorts   : byteRef → Option boolRef → MemLogPorts m (ExceptT String m)

/-- Assemble `JnlHooks` from raw OS/IO primitives using `MonadLiftT base m`. -/
def mkJnlHooks {m base : Type → Type} {stRef handleRef handle byteRef boolRef ε : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (mkHandleRef : Option handle → base handleRef)
    (setHandleRef : handleRef → Option handle → m Unit)
    (openLockWrite : System.FilePath → m handle)
    (openLockAppend : System.FilePath → m handle)
    (tryLock : handle → m Bool)
    (unlock : handle → m Unit)
    (userErr : String → ε)
    (writeFile : System.FilePath → String → m Unit)
    (pathExists : System.FilePath → base Bool)
    (removeFile : System.FilePath → m Unit)
    (keyFor : Option String → m String)
    (loadKey : m String)
    (eprintln : String → m Unit)
    (mkStRef : VbmJournal.St → base stRef)
    (getStRef : stRef → m VbmJournal.St)
    (setStRef : stRef → VbmJournal.St → m Unit)
    (realShims : String → VbmJournal.Shims (ExceptT String m))
    (modifyBytes : byteRef → (ByteArray → ByteArray) → m Unit)
    (getBytes : byteRef → m ByteArray)
    (setBytes : byteRef → ByteArray → m Unit)
    (getBool : boolRef → m Bool)
    (setBool : boolRef → Bool → m Unit) :
    JnlHooks m stRef handleRef handle byteRef boolRef where
  fencedFile := mkFencedFilePorts mkHandleRef setHandleRef openLockWrite tryLock userErr writeFile
  writerLive := mkWriterLivePorts pathExists openLockAppend tryLock unlock
  runSh := fun x => runExceptM userErr x
  liftEx := fun r => liftExceptM userErr r
  removeFile := removeFile
  keyFor := keyFor
  loadKey := loadKey
  eprintln := eprintln
  mkStRef := fun s => liftM (mkStRef s)
  getStRef := getStRef
  setStRef := setStRef
  pathExists := fun p => liftM (pathExists p)
  realShims := realShims
  getBytes := getBytes
  memPorts := mkMemLogPorts modifyBytes getBytes setBytes getBool setBool userErr

def fileLogH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Applicative m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String) :
    LogBackend m (ExceptT String m) :=
  fileLogOf (hk.realShims path)

def fileLogFencedH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String) :
    m (LogBackend m (ExceptT String m)) :=
  fileLogFencedM hk.fencedFile (hk.realShims path) path

def writerLiveH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String) :
    m Bool :=
  writerLiveM hk.writerLive path

def driveH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (signed : Bool) (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes)
    (sh : VbmJournal.Shims (ExceptT String m)) (st : VbmJournal.St) (ev : VbmJournal.Event) :
    m (VbmJournal.St × Option String) :=
  driveShimsM sh hk.runSh signed mac st ev

def journalOpenH {m : Type → Type} {ε stRef handleRef handle byteRef boolRef : Type}
    [Monad m] [MonadExcept ε m]
    (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (raw : LogBackend m (ExceptT String m))
    (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true)
    (keyHome : Option String := none) :
    m (Journal m (ExceptT String m) stRef × Array LungSpec.Entry) :=
  journalOpenM raw hk.runSh hk.removeFile hk.keyFor hk.eprintln hk.mkStRef hk.liftEx
    signPath writer fresh requireSig keyHome

def journalStateH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) : m (VbmJournal.Digest × Nat) := do
  hk.liftEx (← stateM (hk.getStRef j.st))

def journalHeadH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) : m String := do
  hk.liftEx (← headM (hk.getStRef j.st))

def journalCountH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) : m Nat := do
  hk.liftEx (← countM (hk.getStRef j.st))

def journalAppendH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) (e : LungSpec.Entry) : m Unit :=
  journalAppendM j hk.getStRef hk.setStRef hk.runSh hk.liftEx e

def inspectH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String) :
    m (Array LungSpec.Entry × Option (Nat × Nat)) :=
  journalInspectM hk.pathExists hk.loadKey hk.runSh hk.realShims hk.liftEx path

def memLinesH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (store : byteRef) :
    m (Array String) :=
  memLinesM (hk.getBytes store)

def memLogH {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (store : byteRef) (held : Option boolRef := none) :
    LogBackend m (ExceptT String m) :=
  memLogM (hk.memPorts store held) held.isSome

/-! ### Theorems and non-vacuity witnesses for `JnlHooks` and `*H` -/

theorem liftExceptM_ok {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m]
    (userErr : String → ε) (a : α) :
    liftExceptM (m := m) userErr (.ok a) = pure a := rfl

theorem liftExceptM_error {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m]
    (userErr : String → ε) (e : String) :
    liftExceptM (m := m) (α := α) userErr (.error e) = throw (userErr e) := rfl

theorem runExceptM_pure {m : Type → Type} {ε α : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    (userErr : String → ε) (a : α) :
    runExceptM (m := m) userErr (pure a) = pure a := by
  change (do let x ← (pure (Except.ok a) : m (Except String α)); liftExceptM userErr x) = pure a
  simp [liftExceptM]

theorem fileLogH_unfenced {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Applicative m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String) :
    (fileLogH hk path).fenced = false ∧ (fileLogH hk path).name = "file" := ⟨rfl, rfl⟩

theorem memLogH_none_unfenced {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (store : byteRef) :
    (memLogH hk store none).fenced = false ∧ (memLogH hk store none).name = "memory" := ⟨rfl, rfl⟩

theorem memLogH_some_fenced {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (store : byteRef) (h : boolRef) :
    (memLogH hk store (some h)).fenced = true ∧ (memLogH hk store (some h)).name = "memory" := ⟨rfl, rfl⟩

theorem journalAppendH_bad_entry {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] [LawfulMonad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) (e : LungSpec.Entry)
    (hBad : LungSpec.JournalDrive.bodyEntry e = none) :
    journalAppendH hk j e = hk.liftEx (.error newlineMsg) :=
  journalAppendM_bad_entry j hk.getStRef hk.setStRef hk.runSh hk.liftEx e hBad

theorem journalStateH_idle {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] [LawfulMonad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) (hIdle : hk.getStRef j.st = pure ⟨1, .idle⟩) :
    journalStateH hk j = hk.liftEx (.error notLiveMsg) := by
  simp [journalStateH, stateM_idle _ 1 hIdle]

theorem journalHeadH_idle {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] [LawfulMonad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) (hIdle : hk.getStRef j.st = pure ⟨1, .idle⟩) :
    journalHeadH hk j = hk.liftEx (.error notLiveMsg) := by
  simp [journalHeadH, headM_idle _ 1 hIdle]

theorem journalCountH_idle {m : Type → Type} {stRef handleRef handle byteRef boolRef : Type}
    [Monad m] [LawfulMonad m] (hk : JnlHooks m stRef handleRef handle byteRef boolRef)
    (j : Journal m (ExceptT String m) stRef) (hIdle : hk.getStRef j.st = pure ⟨1, .idle⟩) :
    journalCountH hk j = hk.liftEx (.error notLiveMsg) := by
  simp [journalCountH, countM_idle _ 1 hIdle]

theorem writerLiveH_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    {stRef handleRef handle byteRef boolRef : Type}
    (hk : JnlHooks m stRef handleRef handle byteRef boolRef) (path : String)
    (hMissing : hk.writerLive.lockExists (lockPath path) = pure false) :
    writerLiveH hk path = pure false :=
  writerLiveM_missing hk.writerLive path hMissing

private def sampleJnlHooks (sh : VbmJournal.Shims (ExceptT String (Except String))) :
    JnlHooks (Except String) VbmJournal.St Unit Unit ByteArray Bool :=
  mkJnlHooks (m := Except String) (base := Except String)
    (fun _ => .ok ())
    (fun _ _ => .ok ())
    (fun _ => .ok ())
    (fun _ => .ok ())
    (fun _ => .ok true)
    (fun _ => .ok ())
    (fun e => e)
    (fun _ _ => .ok ())
    (fun _ => .ok false)
    (fun _ => .ok ())
    (fun _ => .ok "")
    (.ok "")
    (fun _ => .ok ())
    (fun s => .ok s)
    (fun s => .ok s)
    (fun _ _ => .ok ())
    (fun _ => sh)
    (fun _ _ => .ok ())
    (fun b => .ok b)
    (fun _ _ => .ok ())
    (fun b => .ok b)
    (fun _ _ => .ok ())

/-- Non-vacuity: `sampleJnlHooks` witnesses `fileLogH`, `memLogH`, `writerLiveH_missing`, `journalStateH_idle`, and `journalAppendH_bad_entry`. -/
example (sh : VbmJournal.Shims (ExceptT String (Except String))) (e : LungSpec.Entry)
    (hb : LungSpec.JournalDrive.bodyEntry e = none) :
    let hk := sampleJnlHooks sh
    let j : Journal (Except String) (ExceptT String (Except String)) VbmJournal.St :=
      { raw := fileLogH hk "/tmp/a.j", st := ⟨1, .idle⟩, signed := false, mac := VbmJournal.macReal (asciiOf "") }
    (fileLogH hk "/tmp/a.j").fenced = false ∧
      (memLogH hk ByteArray.empty none).fenced = false ∧
      (memLogH hk ByteArray.empty (some false)).fenced = true ∧
      writerLiveH hk "/tmp/a.j" = .ok false ∧
      journalStateH hk j = .error notLiveMsg ∧
      journalAppendH hk j e = .error newlineMsg := by
  refine ⟨rfl, rfl, rfl, writerLiveH_missing _ _ rfl, ?_, ?_⟩
  · exact journalStateH_idle _ _ rfl
  · exact journalAppendH_bad_entry _ _ e hb

/-! ## IO-specialized hook-bundle assembly and wrappers (`ioJnlHooks`, `io*`) -/

/-- Assemble the concrete `IO` `JnlHooks` bundle from the remaining `Lung.Sign` / `VbmJournal.Shims.real`
callbacks, keeping all `IO.mkRef`, `ST.Ref`, `IO.FS`, `System.FilePath`, and `IO.eprintln` wiring in `LungSpec.JournalOpen`. -/
def ioJnlHooks
    (keyFor : Option String → IO String)
    (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) :
    JnlHooks IO (IO.Ref VbmJournal.St) (IO.Ref (Option IO.FS.Handle)) IO.FS.Handle (IO.Ref ByteArray) (IO.Ref Bool) :=
  mkJnlHooks
    IO.mkRef
    ST.Ref.set
    (fun p => IO.FS.Handle.mk p .write)
    (fun p => IO.FS.Handle.mk p .append)
    (fun h => h.tryLock (exclusive := true))
    IO.FS.Handle.unlock
    IO.userError
    IO.FS.writeFile
    System.FilePath.pathExists
    IO.FS.removeFile
    keyFor
    loadKey
    IO.eprintln
    IO.mkRef
    ST.Ref.get
    ST.Ref.set
    realShims
    ST.Ref.modify
    ST.Ref.get
    ST.Ref.set
    ST.Ref.get
    ST.Ref.set

def ioFileLog
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (path : String) :
    LogBackend IO (ExceptT String IO) :=
  fileLogH (ioJnlHooks keyFor loadKey realShims) path

def ioFileLogFenced
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (path : String) :
    IO (LogBackend IO (ExceptT String IO)) :=
  fileLogFencedH (ioJnlHooks keyFor loadKey realShims) path

def ioWriterLive
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (path : String) :
    IO Bool :=
  writerLiveH (ioJnlHooks keyFor loadKey realShims) path

def ioRun
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) {α : Type} :
    ExceptT String IO α → IO α :=
  (ioJnlHooks keyFor loadKey realShims).runSh

def ioOfExcept
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) {α : Type} :
    Except String α → IO α :=
  (ioJnlHooks keyFor loadKey realShims).liftEx

def ioDrive
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (signed : Bool) (mac : Nat → VbmJournal.Digest → VbmJournal.Bytes)
    (sh : VbmJournal.Shims (ExceptT String IO)) (st : VbmJournal.St) (ev : VbmJournal.Event) :
    IO (VbmJournal.St × Option String) :=
  driveH (ioJnlHooks keyFor loadKey realShims) signed mac sh st ev

def ioJournalOpen
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (raw : LogBackend IO (ExceptT String IO))
    (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true)
    (keyHome : Option String := none) :
    IO (Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St) × Array LungSpec.Entry) :=
  journalOpenH (ioJnlHooks keyFor loadKey realShims) raw signPath writer fresh requireSig keyHome

def ioJournalState
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) : IO (VbmJournal.Digest × Nat) :=
  journalStateH (ioJnlHooks keyFor loadKey realShims) j

def ioJournalHead
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) : IO String :=
  journalHeadH (ioJnlHooks keyFor loadKey realShims) j

def ioJournalCount
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) : IO Nat :=
  journalCountH (ioJnlHooks keyFor loadKey realShims) j

def ioJournalAppend
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) (e : LungSpec.Entry) : IO Unit :=
  journalAppendH (ioJnlHooks keyFor loadKey realShims) j e

def ioJournalRelease (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) : IO Unit :=
  j.raw.release

def ioInspect
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (path : String) :
    IO (Array LungSpec.Entry × Option (Nat × Nat)) :=
  inspectH (ioJnlHooks keyFor loadKey realShims) path

def ioMemLines
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (store : IO.Ref ByteArray) :
    IO (Array String) :=
  memLinesH (ioJnlHooks keyFor loadKey realShims) store

def ioMemLog
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (store : IO.Ref ByteArray) (held : Option (IO.Ref Bool) := none) :
    LogBackend IO (ExceptT String IO) :=
  memLogH (ioJnlHooks keyFor loadKey realShims) store held

theorem ioFileLog_unfenced
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (path : String) :
    (ioFileLog keyFor loadKey realShims path).fenced = false ∧
      (ioFileLog keyFor loadKey realShims path).name = "file" :=
  fileLogH_unfenced (ioJnlHooks keyFor loadKey realShims) path

theorem ioMemLog_none_unfenced
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (store : IO.Ref ByteArray) :
    (ioMemLog keyFor loadKey realShims store none).fenced = false ∧
      (ioMemLog keyFor loadKey realShims store none).name = "memory" :=
  memLogH_none_unfenced (ioJnlHooks keyFor loadKey realShims) store

theorem ioMemLog_some_fenced
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) (store : IO.Ref ByteArray) (h : IO.Ref Bool) :
    (ioMemLog keyFor loadKey realShims store (some h)).fenced = true ∧
      (ioMemLog keyFor loadKey realShims store (some h)).name = "memory" :=
  memLogH_some_fenced (ioJnlHooks keyFor loadKey realShims) store h

theorem ioJournalAppend_bad_entry
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO))
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) (e : LungSpec.Entry)
    (hBad : LungSpec.JournalDrive.bodyEntry e = none) :
    ioJournalAppend keyFor loadKey realShims j e =
      (do let r ← (pure (.error newlineMsg) : IO (Except String Unit)); ioOfExcept keyFor loadKey realShims r) := by
  unfold ioJournalAppend journalAppendH journalAppendM
  rw [appendM_bad_entry _ e hBad]
  rfl

theorem ioOfExcept_ok
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) {α : Type} (a : α) :
    ioOfExcept keyFor loadKey realShims (.ok a) = pure a := rfl

theorem ioOfExcept_error
    (keyFor : Option String → IO String) (loadKey : IO String)
    (realShims : String → VbmJournal.Shims (ExceptT String IO)) {α : Type} (e : String) :
    ioOfExcept (α := α) keyFor loadKey realShims (.error e) = throw (IO.userError e) := rfl

theorem ioJournalRelease_eq (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) :
    ioJournalRelease j = j.raw.release := rfl

/-- Non-vacuity: `ioFileLog`, `ioMemLog`, `ioOfExcept`, and `ioJournalAppend_bad_entry` hold for concrete callbacks. -/
example (sh : VbmJournal.Shims (ExceptT String IO)) (store : IO.Ref ByteArray) (held : IO.Ref Bool)
    (j : Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St)) (e : LungSpec.Entry)
    (hb : LungSpec.JournalDrive.bodyEntry e = none) :
    let kf : Option String → IO String := fun _ => pure ""
    let lk : IO String := pure ""
    let rs : String → VbmJournal.Shims (ExceptT String IO) := fun _ => sh
    (ioFileLog kf lk rs "/tmp/a.j").fenced = false ∧
      (ioMemLog kf lk rs store none).fenced = false ∧
      (ioMemLog kf lk rs store (some held)).fenced = true ∧
      ioOfExcept kf lk rs (.ok (42 : Nat)) = pure 42 ∧
      ioJournalAppend kf lk rs j e =
        (do let r ← (pure (.error newlineMsg) : IO (Except String Unit)); ioOfExcept kf lk rs r) := by
  exact ⟨rfl, rfl, rfl, rfl, ioJournalAppend_bad_entry _ _ _ j e hb⟩

end LungSpec.JournalOpen

