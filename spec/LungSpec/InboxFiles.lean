/-! # The inbox directory's file names and port orchestration (glue F2b, I-03)

A member's inbox is a directory of files named by correlation id (`ID.msg`), acknowledged items moved to `done/`, and a send is written under a hidden temporary name and renamed (`.ID.tmp` then `ID.msg`: it
appears whole or not at all). `Lung.Inbox` and `Lung.InboxPort` bind I/O ports (`IO.FS`, `IO.Ref`) to the pure and monadic orchestration here:

* **An item is a `.msg` file that is not hidden** (`isItem_msg`, `isItem_hidden`): a hidden name is never an item, and the temporary file of a send in flight (`tmpFile`) is hidden, so a half-written message is never listed or taken.
* **How many were ever sent is how many `.msg` names the directory and `done/` hold** (`count_append`, `count_nil`, `count_cons`, `countM_missing`): pending and acknowledged items are each counted once, hidden ones included (they are the sequence number's, never a delivery's).
* **Idempotent send, drain, and at-least-once directory/memory port orchestration** (`sendM`, `drainM`, `dirListM`, `dirAckM`, `memListM`, `memAckM`, `memSendM`): sending an existing pending or acknowledged id returns `false` without overwriting; acknowledging moves `ID.msg` into `done/`; listing a missing directory returns `#[]`.

What is **not** proved: that the directory lists what is in it, that a rename is atomic (the filesystem's). -/
namespace LungSpec.InboxFiles

/-- An inbox item: correlation id and payload text. -/
structure Item where
  id   : String
  text : String
  deriving Repr, BEq, DecidableEq

/-- The file of an item, by its correlation id. -/
def itemFile (id : String) : String := s!"{id}.msg"

/-- The file a send is written to before it is renamed. -/
def tmpFile (id : String) : String := s!".{id}.tmp"

/-- Is a name in the inbox directory a message file (hidden or not)? -/
def isMsg (name : String) : Bool := name.endsWith ".msg"

/-- Is it a pending item: a message file that is not hidden. -/
def isItem (name : String) : Bool := name.endsWith ".msg" && !name.startsWith "."

/-- The id of an item file: its name without `.msg`. -/
def itemId (name : String) : String := (name.dropEnd 4).toString

/-- How many message files a listing holds. -/
def count (names : List String) : Nat := (names.filter isMsg).length

/-- The acknowledged-items subdirectory of an inbox directory. -/
def doneDir (dir : System.FilePath) : System.FilePath := dir / "done"

/-- The pending item file path for `id` in `dir`. -/
def itemPath (dir : System.FilePath) (id : String) : System.FilePath := dir / itemFile id

/-- The acknowledged item file path for `id` in `dir`. -/
def donePath (dir : System.FilePath) (id : String) : System.FilePath := doneDir dir / itemFile id

/-- The temporary staging file path for `id` in `dir`. -/
def tmpPath (dir : System.FilePath) (id : String) : System.FilePath := dir / tmpFile id

/-- Sort directory entries deterministically by file name. -/
def sortDirEntries (entries : Array IO.FS.DirEntry) : Array IO.FS.DirEntry :=
  entries.qsort (·.fileName < ·.fileName)

/-- Read and deterministically sort directory entries over a `readDir` port. -/
def sortedEntriesM {m : Type → Type} [Monad m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (dir : System.FilePath) : m (Array IO.FS.DirEntry) := do
  pure (sortDirEntries (← readDir dir))

/-- Send `text` under correlation id `cid` via filesystem ports. Returns whether it was newly queued. -/
def sendM {m : Type → Type} [Monad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (cid text : String) : m Bool := do
  createDirAll (doneDir dir)
  let f := itemPath dir cid
  if ← pathExists f then return false
  if ← pathExists (donePath dir cid) then return false
  let tmp := tmpPath dir cid
  writeFile tmp text
  rename tmp f
  return true

/-- Take every pending item, oldest name first, moving each to `done/` so it is delivered once. -/
def drainM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) : m (Array String) := do
  if !(← pathExists dir) then return #[]
  let entries := (← sortedEntries dir).filter fun e => isItem e.fileName
  let mut out := #[]
  for e in entries do
    out := out.push (← readFile e.path)
    createDirAll (doneDir dir)
    rename e.path (doneDir dir / e.fileName)
  pure out

/-- How many items were ever sent (pending or done): `count` of the names in `dir` and `doneDir dir`. -/
def countM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (dir : System.FilePath) : m Nat := do
  let mut names : List String := []
  for d in [dir, doneDir dir] do
    if ← pathExists d then
      for e in (← readDir d) do names := e.fileName :: names
  pure (count names)

/-- List pending items in id order for the memory backend. -/
def memList (pending : Array Item) : Array Item :=
  pending.qsort (·.id < ·.id)

/-- Acknowledge `id` in the memory backend: move matching item from `pending` to `done` (idempotent). -/
def memAck (pending done : Array Item) (id : String) : Array Item × Array Item :=
  match pending.find? (·.id == id) with
  | some it => (pending.filter (·.id != id), done.push it)
  | none => (pending, done)

/-- Queue `(id, text)` in the memory backend if `id` is neither pending nor done. -/
def memSend (pending done : Array Item) (id text : String) : Bool × Array Item :=
  if pending.any (·.id == id) || done.any (·.id == id) then (false, pending)
  else (true, pending.push ⟨id, text⟩)

/-- Monadic memory-backend `list` over a `getPending` port. -/
def memListM {m : Type → Type} [Monad m] (getPending : m (Array Item)) : m (Array Item) := do
  pure (memList (← getPending))

/-- Monadic memory-backend `ack` over `pending`/`done` state ports. -/
def memAckM {m : Type → Type} [Monad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyDone : (Array Item → Array Item) → m Unit)
    (id : String) : m Unit := do
  let p ← getPending
  match p.find? (·.id == id) with
  | some it => setPending (p.filter (·.id != id)); modifyDone (·.push it)
  | none => pure ()

/-- Monadic memory-backend `send` over `pending`/`done` state ports. -/
def memSendM {m : Type → Type} [Monad m]
    (getPending : m (Array Item))
    (getDone : m (Array Item))
    (modifyPending : (Array Item → Array Item) → m Unit)
    (id text : String) : m Bool := do
  if (← getPending).any (·.id == id) || (← getDone).any (·.id == id) then return false
  modifyPending (·.push ⟨id, text⟩); return true

/-- Monadic directory-backend `list`: pending items in id order. -/
def dirListM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath) : m (Array Item) := do
  if !(← pathExists dir) then return #[]
  let entries := (← sortedEntries dir).filter fun e => isItem e.fileName
  entries.mapM fun e => do pure ⟨itemId e.fileName, ← readFile e.path⟩

/-- Monadic directory-backend `ack`: move `itemPath dir id` to `donePath dir id` if present. -/
def dirAckM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (id : String) : m Unit := do
  let f := itemPath dir id
  if ← pathExists f then
    createDirAll (doneDir dir)
    rename f (donePath dir id)

/-- Monadic inbox port backend over an effect type `m`. -/
structure BackendM (m : Type → Type) where
  name : String
  list : m (Array Item)                 -- pending items, in id order; an item stays until acknowledged
  ack  : String → m Unit                -- idempotent
  send : String → String → m Bool       -- queue under an id; false when the id was ever sent

/-- Concrete `IO` inbox port backend. -/
abbrev Backend := BackendM IO

/-- Monadic memory-backend builder over `pending`/`done` state ports. -/
def memBackendM {m : Type → Type} [Monad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyPending : (Array Item → Array Item) → m Unit)
    (getDone : m (Array Item))
    (modifyDone : (Array Item → Array Item) → m Unit) : BackendM m where
  name := "memory"
  list := memListM getPending
  ack id := memAckM getPending setPending modifyDone id
  send id text := memSendM getPending getDone modifyPending id text

/-- Monadic directory-backend builder over filesystem ports. -/
def dirBackendM {m : Type → Type} [Monad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) : BackendM m where
  name := "directory"
  list := dirListM pathExists (sortedEntriesM readDir) readFile dir
  ack id := dirAckM pathExists createDirAll rename dir id
  send id text := sendM createDirAll pathExists writeFile rename dir id text

/-- Concrete `IO` memory-backend builder over `IO.Ref`s. -/
def ioMemBackend (pending done : IO.Ref (Array Item)) : Backend :=
  memBackendM pending.get pending.set pending.modify done.get done.modify

/-- Concrete `IO` directory-backend builder binding `IO.FS` ports. -/
def ioDirBackend (dir : System.FilePath) : Backend :=
  dirBackendM IO.FS.createDirAll (·.pathExists) (·.readDir) IO.FS.readFile IO.FS.writeFile IO.FS.rename dir

/-- Concrete `IO` wrapper for `sendM` binding `IO.FS` ports. -/
def ioSend (dir : System.FilePath) (cid text : String) : IO Bool :=
  sendM IO.FS.createDirAll (·.pathExists) IO.FS.writeFile IO.FS.rename dir cid text

/-- Concrete `IO` wrapper for `sortedEntriesM` binding `IO.FS` ports. -/
def ioSortedEntries (dir : System.FilePath) : IO (Array IO.FS.DirEntry) :=
  sortedEntriesM (·.readDir) dir

/-- Concrete `IO` wrapper for `drainM` binding `IO.FS` ports. -/
def ioDrain (dir : System.FilePath) : IO (Array String) :=
  drainM (m := IO) (·.pathExists) ioSortedEntries IO.FS.readFile IO.FS.createDirAll IO.FS.rename dir

/-- Concrete `IO` wrapper for `countM` binding `IO.FS` ports. -/
def ioCount (dir : System.FilePath) : IO Nat :=
  countM (m := IO) (·.pathExists) (·.readDir) dir

/-! ## Theorems & non-vacuity witnesses -/

theorem isItem_msg (n : String) (h : isItem n = true) : isMsg n = true := by
  simp only [isItem, isMsg, Bool.and_eq_true] at *
  exact h.1

theorem isItem_hidden (n : String) (h : n.startsWith "." = true) : isItem n = false := by simp [isItem, h]

theorem count_nil : count [] = 0 := rfl

theorem count_cons (n : String) (ns : List String) : count (n :: ns) = count ns + if isMsg n then 1 else 0 := by
  unfold count
  by_cases h : isMsg n = true <;> simp [h]

theorem count_append (a b : List String) : count (a ++ b) = count a + count b := by
  simp [count, List.filter_append]

theorem doneDir_eq (dir : System.FilePath) : doneDir dir = dir / "done" := rfl

theorem itemPath_eq (dir : System.FilePath) (id : String) : itemPath dir id = dir / itemFile id := rfl

theorem donePath_eq (dir : System.FilePath) (id : String) : donePath dir id = doneDir dir / itemFile id := rfl

theorem tmpPath_eq (dir : System.FilePath) (id : String) : tmpPath dir id = dir / tmpFile id := rfl

theorem sortedEntriesM_id (readDir : System.FilePath → Id (Array IO.FS.DirEntry)) (dir : System.FilePath) :
    sortedEntriesM (m := Id) readDir dir = sortDirEntries (readDir dir) := rfl

theorem sortDirEntries_empty : sortDirEntries #[] = #[] := by
  simp [sortDirEntries, Array.qsort]

theorem sendM_pending_exists {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (cid text : String)
    (hmk : createDirAll (doneDir dir) = pure ())
    (hex : pathExists (itemPath dir cid) = pure true) :
    sendM createDirAll pathExists writeFile rename dir cid text = pure false := by
  simp [sendM, hmk, hex]

theorem sendM_done_exists {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (cid text : String)
    (hmk : createDirAll (doneDir dir) = pure ())
    (hp : pathExists (itemPath dir cid) = pure false)
    (hd : pathExists (donePath dir cid) = pure true) :
    sendM createDirAll pathExists writeFile rename dir cid text = pure false := by
  simp [sendM, hmk, hp, hd]

theorem sendM_fresh {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (cid text : String)
    (hp : pathExists (itemPath dir cid) = pure false)
    (hd : pathExists (donePath dir cid) = pure false) :
    sendM createDirAll pathExists writeFile rename dir cid text = (do
      createDirAll (doneDir dir)
      writeFile (tmpPath dir cid) text
      rename (tmpPath dir cid) (itemPath dir cid)
      pure true) := by
  simp [sendM, hp, hd]

theorem drainM_missing_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath)
    (hmissing : pathExists dir = pure false) :
    drainM pathExists sortedEntries readFile createDirAll rename dir = pure #[] := by
  simp [drainM, hmissing]

theorem drainM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath)
    (hex : pathExists dir = pure true)
    (hempty : sortedEntries dir = pure #[]) :
    drainM pathExists sortedEntries readFile createDirAll rename dir = pure #[] := by
  simp [drainM, hex, hempty]

theorem countM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (dir : System.FilePath)
    (h1 : pathExists dir = pure false)
    (h2 : pathExists (doneDir dir) = pure false) :
    countM pathExists readDir dir = pure 0 := by
  simp [countM, h1, h2, count_nil]

theorem memList_empty : memList #[] = #[] := by
  simp [memList, Array.qsort]

theorem memListM_id (p : Array Item) :
    memListM (m := Id) (pure p) = memList p := rfl

theorem memAck_none (pending done : Array Item) (id : String)
    (h : pending.find? (·.id == id) = none) :
    memAck pending done id = (pending, done) := by
  simp [memAck, h]

theorem memAck_some (pending done : Array Item) (id : String) (it : Item)
    (h : pending.find? (·.id == id) = some it) :
    memAck pending done id = (pending.filter (·.id != id), done.push it) := by
  simp [memAck, h]

theorem memAckM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyDone : (Array Item → Array Item) → m Unit)
    (pending : Array Item) (id : String)
    (hp : getPending = pure pending)
    (hnone : pending.find? (·.id == id) = none) :
    memAckM getPending setPending modifyDone id = pure () := by
  simp [memAckM, hp, hnone]

theorem memSend_dup_pending (pending done : Array Item) (id text : String)
    (h : pending.any (·.id == id) = true) :
    memSend pending done id text = (false, pending) := by
  simp [memSend, h]

theorem memSend_dup_done (pending done : Array Item) (id text : String)
    (h : done.any (·.id == id) = true) :
    memSend pending done id text = (false, pending) := by
  simp [memSend, h]

theorem memSend_fresh (pending done : Array Item) (id text : String)
    (hp : pending.any (·.id == id) = false)
    (hd : done.any (·.id == id) = false) :
    memSend pending done id text = (true, pending.push ⟨id, text⟩) := by
  simp [memSend, hp, hd]

theorem memSendM_dup_pending {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending getDone : m (Array Item))
    (modifyPending : (Array Item → Array Item) → m Unit)
    (pending done : Array Item) (id text : String)
    (hp : getPending = pure pending)
    (hd : getDone = pure done)
    (hdup : pending.any (·.id == id) = true) :
    memSendM getPending getDone modifyPending id text = pure false := by
  have hne : ∃ i, ∃ h : i < pending.size, pending[i].id = id := by
    simpa [Array.any_eq_true] using hdup
  rcases hne with ⟨i, hi, hid⟩
  simp [memSendM, hp, hd]
  intro hno
  exact False.elim (hno i hi hid)

theorem memSendM_dup_done {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending getDone : m (Array Item))
    (modifyPending : (Array Item → Array Item) → m Unit)
    (pending done : Array Item) (id text : String)
    (hp : getPending = pure pending)
    (hd : getDone = pure done)
    (hdup : done.any (·.id == id) = true) :
    memSendM getPending getDone modifyPending id text = pure false := by
  have hne : ∃ i, ∃ h : i < done.size, done[i].id = id := by
    simpa [Array.any_eq_true] using hdup
  rcases hne with ⟨i, hi, hid⟩
  simp [memSendM, hp, hd]
  intro _ hno
  exact False.elim (hno i hi hid)

theorem memSendM_fresh {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending getDone : m (Array Item))
    (modifyPending : (Array Item → Array Item) → m Unit)
    (pending done : Array Item) (id text : String)
    (hp : getPending = pure pending)
    (hd : getDone = pure done)
    (h1 : pending.any (·.id == id) = false)
    (h2 : done.any (·.id == id) = false) :
    memSendM getPending getDone modifyPending id text = (do
      modifyPending (·.push ⟨id, text⟩)
      pure true) := by
  have hp' : ∀ i (hi : i < pending.size), pending[i].id ≠ id := by
    intro i hi heq
    have : pending.any (·.id == id) = true := Array.any_eq_true.mpr ⟨i, hi, by simp [heq]⟩
    simp [h1] at this
  have hd' : ∀ i (hi : i < done.size), done[i].id ≠ id := by
    intro i hi heq
    have : done.any (·.id == id) = true := Array.any_eq_true.mpr ⟨i, hi, by simp [heq]⟩
    simp [h2] at this
  simp [memSendM, hp, hd, hp', hd']

theorem dirListM_missing_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath)
    (hmissing : pathExists dir = pure false) :
    dirListM pathExists sortedEntries readFile dir = pure #[] := by
  simp [dirListM, hmissing]

theorem dirListM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath)
    (hex : pathExists dir = pure true)
    (hempty : sortedEntries dir = pure #[]) :
    dirListM pathExists sortedEntries readFile dir = pure #[] := by
  simp [dirListM, hex, hempty]

theorem dirAckM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (id : String)
    (hmissing : pathExists (itemPath dir id) = pure false) :
    dirAckM pathExists createDirAll rename dir id = pure () := by
  simp [dirAckM, hmissing]

theorem dirAckM_present {m : Type → Type} [Monad m] [LawfulMonad m]
    (pathExists : System.FilePath → m Bool)
    (createDirAll : System.FilePath → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (id : String)
    (hpresent : pathExists (itemPath dir id) = pure true) :
    dirAckM pathExists createDirAll rename dir id = (do
      createDirAll (doneDir dir)
      rename (itemPath dir id) (donePath dir id)) := by
  simp [dirAckM, hpresent]

-- Non-vacuity witnesses for the conditional theorems above
example :
    sendM (m := Id) (fun _ => ()) (fun p => p == itemPath "/ib" "c1") (fun _ _ => ()) (fun _ _ => ())
      "/ib" "c1" "hi" = false :=
  sendM_pending_exists (m := Id) (fun _ => ()) (fun p => p == itemPath "/ib" "c1")
    (fun _ _ => ()) (fun _ _ => ()) "/ib" "c1" "hi" rfl (by simp [pure])

example :
    dirAckM (m := Id) (fun _ => false) (fun _ => ()) (fun _ _ => ()) "/ib" "c1" = () := rfl

example :
    sendM (m := Id) (fun _ => ()) (fun _ => false) (fun _ _ => ()) (fun _ _ => ())
      "/ib" "c1" "hi" = true := rfl

example :
    drainM (m := Id) (fun _ => false) (fun _ => #[]) (fun _ => "") (fun _ => ()) (fun _ _ => ()) "/ib" = #[] := rfl

example :
    countM (m := Id) (fun _ => false) (fun _ => #[]) "/ib" = 0 := rfl

example :
    memSend #[⟨"a", "first"⟩] #[] "a" "again" = (false, #[⟨"a", "first"⟩]) := by
  simp [memSend]

example :
    memSend #[] #[⟨"a", "first"⟩] "a" "after" = (false, #[]) := by
  simp [memSend]

example :
    memSend #[] #[] "a" "first" = (true, #[⟨"a", "first"⟩]) := by
  simp [memSend]

example :
    memAck #[⟨"a", "first"⟩, ⟨"b", "second"⟩] #[] "a" = (#[⟨"b", "second"⟩], #[⟨"a", "first"⟩]) := by decide

example :
    memAck #[⟨"b", "second"⟩] #[⟨"a", "first"⟩] "a" = (#[⟨"b", "second"⟩], #[⟨"a", "first"⟩]) := by decide

example :
    dirListM (m := Id) (fun _ => false) (fun _ => #[]) (fun _ => "") "/ib" = #[] := rfl

theorem memBackendM_name {m : Type → Type} [Monad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyPending : (Array Item → Array Item) → m Unit)
    (getDone : m (Array Item))
    (modifyDone : (Array Item → Array Item) → m Unit) :
    (memBackendM getPending setPending modifyPending getDone modifyDone).name = "memory" := rfl

theorem memBackendM_list {m : Type → Type} [Monad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyPending : (Array Item → Array Item) → m Unit)
    (getDone : m (Array Item))
    (modifyDone : (Array Item → Array Item) → m Unit) :
    (memBackendM getPending setPending modifyPending getDone modifyDone).list = memListM getPending := rfl

theorem memBackendM_ack_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyPending : (Array Item → Array Item) → m Unit)
    (getDone : m (Array Item))
    (modifyDone : (Array Item → Array Item) → m Unit)
    (pending : Array Item) (id : String)
    (hp : getPending = pure pending)
    (hnone : pending.find? (·.id == id) = none) :
    (memBackendM getPending setPending modifyPending getDone modifyDone).ack id = pure () :=
  memAckM_none getPending setPending modifyDone pending id hp hnone

theorem memBackendM_send_dup_pending {m : Type → Type} [Monad m] [LawfulMonad m]
    (getPending : m (Array Item))
    (setPending : Array Item → m Unit)
    (modifyPending : (Array Item → Array Item) → m Unit)
    (getDone : m (Array Item))
    (modifyDone : (Array Item → Array Item) → m Unit)
    (pending done : Array Item) (id text : String)
    (hp : getPending = pure pending)
    (hd : getDone = pure done)
    (hdup : pending.any (·.id == id) = true) :
    (memBackendM getPending setPending modifyPending getDone modifyDone).send id text = pure false :=
  memSendM_dup_pending getPending getDone modifyPending pending done id text hp hd hdup

theorem dirBackendM_name {m : Type → Type} [Monad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) :
    (dirBackendM createDirAll pathExists readDir readFile writeFile rename dir).name = "directory" := rfl

theorem dirBackendM_list_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath)
    (hmissing : pathExists dir = pure false) :
    (dirBackendM createDirAll pathExists readDir readFile writeFile rename dir).list = pure #[] :=
  dirListM_missing_dir pathExists (sortedEntriesM readDir) readFile dir hmissing

theorem dirBackendM_ack_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (dir : System.FilePath) (id : String)
    (hmissing : pathExists (itemPath dir id) = pure false) :
    (dirBackendM createDirAll pathExists readDir readFile writeFile rename dir).ack id = pure () :=
  dirAckM_missing pathExists createDirAll rename dir id hmissing

theorem ioMemBackend_eq (pending done : IO.Ref (Array Item)) :
    ioMemBackend pending done =
      memBackendM pending.get pending.set pending.modify done.get done.modify := rfl

theorem ioMemBackend_name (pending done : IO.Ref (Array Item)) :
    (ioMemBackend pending done).name = "memory" := rfl

theorem ioDirBackend_eq (dir : System.FilePath) :
    ioDirBackend dir =
      dirBackendM IO.FS.createDirAll (·.pathExists) (·.readDir) IO.FS.readFile IO.FS.writeFile IO.FS.rename dir := rfl

theorem ioDirBackend_name (dir : System.FilePath) :
    (ioDirBackend dir).name = "directory" := rfl

theorem ioSend_eq (dir : System.FilePath) (cid text : String) :
    ioSend dir cid text =
      sendM IO.FS.createDirAll (·.pathExists) IO.FS.writeFile IO.FS.rename dir cid text := rfl

theorem ioSortedEntries_eq (dir : System.FilePath) :
    ioSortedEntries dir = sortedEntriesM (·.readDir) dir := rfl

theorem ioDrain_eq (dir : System.FilePath) :
    ioDrain dir =
      drainM (m := IO) (·.pathExists) ioSortedEntries IO.FS.readFile IO.FS.createDirAll IO.FS.rename dir := rfl

theorem ioCount_eq (dir : System.FilePath) :
    ioCount dir = countM (m := IO) (·.pathExists) (·.readDir) dir := rfl

-- Non-vacuity witnesses for BackendM / ioMemBackend / ioDirBackend theorems
example :
    let b := memBackendM (m := Id) (pure #[⟨"a", "first"⟩]) (fun _ => ()) (fun _ => ()) (pure #[]) (fun _ => ())
    b.name = "memory" ∧ b.ack "b" = () ∧ b.send "a" "again" = false := by
  refine ⟨rfl, ?_, ?_⟩
  · exact memBackendM_ack_none (m := Id) _ _ _ _ _ #[⟨"a", "first"⟩] "b" rfl (by decide)
  · exact memBackendM_send_dup_pending (m := Id) _ _ _ _ _ #[⟨"a", "first"⟩] #[] "a" "again" rfl rfl (by simp)

example :
    let b := dirBackendM (m := Id) (fun _ => ()) (fun _ => false) (fun _ => #[]) (fun _ => "") (fun _ _ => ()) (fun _ _ => ()) "/ib"
    b.name = "directory" ∧ b.list = #[] ∧ b.ack "c1" = () :=
  ⟨rfl, rfl, rfl⟩

example (pending done : IO.Ref (Array Item)) :
    (ioMemBackend pending done).name = "memory" ∧ (ioDirBackend "/ib").name = "directory" ∧
    ioSend "/ib" "c1" "hi" = sendM IO.FS.createDirAll (·.pathExists) IO.FS.writeFile IO.FS.rename "/ib" "c1" "hi" ∧
    ioSortedEntries "/ib" = sortedEntriesM (·.readDir) "/ib" ∧
    ioDrain "/ib" = drainM (m := IO) (·.pathExists) ioSortedEntries IO.FS.readFile IO.FS.createDirAll IO.FS.rename "/ib" ∧
    ioCount "/ib" = countM (m := IO) (·.pathExists) (·.readDir) "/ib" :=
  ⟨ioMemBackend_name pending done, ioDirBackend_name "/ib",
   ioSend_eq "/ib" "c1" "hi", ioSortedEntries_eq "/ib", ioDrain_eq "/ib", ioCount_eq "/ib"⟩

end LungSpec.InboxFiles
