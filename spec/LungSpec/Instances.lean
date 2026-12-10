import LeanJson.Compat
/-! # The instance index: what a run records about itself, what `stop` may do, and which entry a new run takes

Every run records where it lives (its journal, its inbox, its role) in one file of the index. What the file says, how a new run picks the file it writes, which
instances `stop` and `retire` accept and where `watch` reads: these used to be decided by the handler (`Lung.Instances`) around the OS calls (the lock, the
directory, the inbox's `send`). They are decided here; the handler only reads and writes files and asks the OS whether a writer holds the lock.

* **`instance_roundtrip`**: what a run writes (`Instance.toJson`), it reads back, field for field. The index a restart reads is the index that was written.
* **A new run never overwrites another run's entry** (`pickId_safe`). The id used to be `role-(hash journal % 100000)` and the file was written without looking, so
  two journals whose hashes met in the same bucket silently replaced each other's entry: the older instance vanished from `ls`, and `stop` could no longer reach it.
  The id is now the first bucket from the hash on whose entry is free or is this journal's own (`pickId_first`: a journal whose own bucket is free or its own gets
  exactly the id it always got, so every id the old code produced is unchanged unless it would have overwritten something; `pickId_same`: registering the same
  journal again keeps its one entry). **This is a behaviour change, and the only one**; when all 100,000 buckets of a role are held by other journals the run is
  refused rather than overwriting one (`pickId_none`). Two runs registering at the same instant can still read the same free bucket: the handler's write is not atomic
  across processes (the instance index has no lock; a known limit, not a theorem).
* **`stop` reaches a running instance only** (`stopVerdict_send_iff`): an unknown id and a stopped instance are refused, with the words the CLI prints.
* **`retire` and `watch` use the same lookup**: `known`, `journalOf`.

What is not proved: that the hash is spread out (a collision costs a probe, not correctness), that the lock says what is running (the OS), that the inbox
delivers (a port with a conformance suite). -/
open LeanJson.Compat

namespace LungSpec.Instances

structure Instance where
  id : String
  role : String
  journal : String
  inbox : String
  started : Nat
  deriving Repr, Inhabited, DecidableEq

def Instance.toJson (i : Instance) : Json :=
  Json.mkObj [("id", i.id), ("role", i.role), ("journal", i.journal), ("inbox", i.inbox), ("started", i.started)]

/-- Read an index file; every field is required (an entry that lacks one is not listed). -/
def Instance.ofJson (j : Json) : Option Instance := do
  some { id := ← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), role := ← (j.getObjVal? "role").toOption.bind (·.getStr?.toOption),
         journal := ← (j.getObjVal? "journal").toOption.bind (·.getStr?.toOption), inbox := ← (j.getObjVal? "inbox").toOption.bind (·.getStr?.toOption),
         started := (← (j.getObjVal? "started").toOption.bind (·.getNat?.toOption)) }

theorem getNat_ofNat (n : Nat) : (n : Json).getNat? = .ok n := Json.getNat?_nat n

/-- **Round trip.** An entry reads back as written. -/
theorem instance_roundtrip (i : Instance) : Instance.ofJson i.toJson = some i := by
  obtain ⟨id, role, journal, inbox, started⟩ := i
  have hj : Instance.toJson ⟨id, role, journal, inbox, started⟩ =
      Json.obj ⟨[("id", (id : Json)), ("inbox", (inbox : Json)), ("journal", (journal : Json)), ("role", (role : Json)), ("started", (started : Json))]⟩ := by
    simp +decide [Instance.toJson, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry]
  have e1 : (Instance.toJson ⟨id, role, journal, inbox, started⟩).getObjVal? "id" = .ok (id : Json) := by rw [hj]; rfl
  have e2 : (Instance.toJson ⟨id, role, journal, inbox, started⟩).getObjVal? "role" = .ok (role : Json) := by rw [hj]; rfl
  have e3 : (Instance.toJson ⟨id, role, journal, inbox, started⟩).getObjVal? "journal" = .ok (journal : Json) := by rw [hj]; rfl
  have e4 : (Instance.toJson ⟨id, role, journal, inbox, started⟩).getObjVal? "inbox" = .ok (inbox : Json) := by rw [hj]; rfl
  have e5 : (Instance.toJson ⟨id, role, journal, inbox, started⟩).getObjVal? "started" = .ok (started : Json) := by rw [hj]; rfl
  simp only [Instance.ofJson, e1, e2, e3, e4, e5, Except.toOption, Option.bind, getNat_ofNat, Json.getStr?]
  rfl

/-- **Where an agent's inbox is**: the directory its environment names (`LUNG_INBOX`: a steward's or crew coder's, where its parent steers it), else `<journal>.inbox`. The index
records this one, because `stop` writes the owner's stop into the recorded inbox: a stop filed anywhere else is "requested" and never read. -/
def inboxOf (env : Option String) (journal : String) : String := env.getD (journal ++ ".inbox")

theorem inboxOf_env (d journal : String) : inboxOf (some d) journal = d := rfl
theorem inboxOf_default (journal : String) : inboxOf none journal = journal ++ ".inbox" := rfl

/-! ### The files of the index -/

/-- An entry's file inside the index directory, and the owner's retirement mark beside it. -/
def indexFile (id : String) : String := id ++ ".json"
def retiredFile (id : String) : String := id ++ ".retired"

/-- Only `.json` files of the directory are entries (the retirement marks are not). -/
def isIndexFile (name : String) : Bool := name.endsWith ".json"

/-! ### Which entry a new run takes -/

/-- The buckets a role's ids are drawn from. -/
def buckets : Nat := 100000

/-- The bucket a journal's path hashes to. -/
def bucket (journal : String) : Nat := (hash journal).toNat % buckets

/-- The id in bucket `n`. -/
def idAt (role : String) (n : Nat) : String := s!"{role}-{n}"

/-- Probe at most `fuel` buckets from `n` on (wrapping): the first whose entry (`owner id` is the journal that entry records) is free or is `journal`'s own. -/
def probe (role journal : String) (owner : String → Option String) : Nat → Nat → Option String
  | 0, _ => none
  | f + 1, n =>
    match owner (idAt role n) with
    | none => some (idAt role n)
    | some j => if j == journal then some (idAt role n) else probe role journal owner f ((n + 1) % buckets)

/-- The id a run registering `journal` under `role` takes; `none` only when every bucket of the role is held by another journal. -/
def pickId (role journal : String) (owner : String → Option String) : Option String :=
  probe role journal owner buckets (bucket journal)

theorem probe_safe (role journal : String) (owner : String → Option String) :
    ∀ (f n : Nat) (id : String), probe role journal owner f n = some id → owner id = none ∨ owner id = some journal
  | 0, _, _, h => by simp [probe] at h
  | f + 1, n, id, h => by
    unfold probe at h
    split at h
    · rename_i hn; cases h; exact Or.inl hn
    · rename_i j hj
      by_cases hjj : (j == journal) = true
      · simp only [hjj, ite_true] at h; cases h; exact Or.inr (by simp at hjj; rw [hj, hjj])
      · simp only [hjj] at h; exact probe_safe role journal owner f _ id h

/-- **A new run never overwrites another run's entry.** -/
theorem pickId_safe {role journal : String} {owner : String → Option String} {id : String} (h : pickId role journal owner = some id) :
    owner id = none ∨ owner id = some journal := probe_safe role journal owner _ _ id h

/-- A journal whose own bucket is free or its own gets the id the old code gave it. -/
theorem pickId_first (role journal : String) (owner : String → Option String)
    (h : owner (idAt role (bucket journal)) = none ∨ owner (idAt role (bucket journal)) = some journal) :
    pickId role journal owner = some (idAt role (bucket journal)) := by
  have hb : buckets = 99999 + 1 := rfl
  unfold pickId; rw [hb]; unfold probe
  rcases h with h | h <;> simp [h]

/-- Registering the same journal again keeps its entry: a journal that already has one finds it at the first bucket that holds it. -/
theorem pickId_same (role journal : String) (owner : String → Option String) (id : String) (hid : owner id = some journal)
    (hfirst : id = idAt role (bucket journal)) : pickId role journal owner = some id := by
  rw [hfirst] at hid ⊢; exact pickId_first role journal owner (Or.inr hid)

/-- No id means every bucket of the role is held by a different journal. -/
theorem probe_none (role journal : String) (owner : String → Option String) :
    ∀ (f n : Nat), n < buckets → probe role journal owner f n = none →
      ∀ k, k < f → ∃ j, j ≠ journal ∧ owner (idAt role ((n + k) % buckets)) = some j
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | f + 1, n, hn, h, k, hk => by
    unfold probe at h
    split at h
    · simp at h
    · rename_i j hj
      by_cases hjj : (j == journal) = true
      · simp [hjj] at h
      · simp only [hjj] at h
        have hjne : j ≠ journal := by simpa using hjj
        cases k with
        | zero => exact ⟨j, hjne, by rw [Nat.add_zero, Nat.mod_eq_of_lt hn]; exact hj⟩
        | succ k =>
          obtain ⟨j', hj', ho⟩ := probe_none role journal owner f _ (Nat.mod_lt _ (by unfold buckets; omega)) h k (by omega)
          refine ⟨j', hj', ?_⟩
          have : ((n + 1) % buckets + k) % buckets = (n + (k + 1)) % buckets := by unfold buckets; omega
          rw [← this]; exact ho

theorem pickId_none {role journal : String} {owner : String → Option String} (h : pickId role journal owner = none) :
    ∀ k, k < buckets → ∃ j, j ≠ journal ∧ owner (idAt role ((bucket journal + k) % buckets)) = some j :=
  probe_none role journal owner _ _ (Nat.mod_lt _ (by unfold buckets; omega)) h

/-! ### `stop`, `retire` and `watch` -/

/-- The instances with whether a writer holds each one's lock, as `ls` reads them. -/
abbrev Rows := List (Instance × Bool)

/-- The order `ls` lists them in. -/
def sortRows (rows : Array (Instance × Bool)) : Array (Instance × Bool) := rows.qsort fun a b => a.1.id < b.1.id

/-- What `stop` does with an id: refuse (with the words printed), or write a stop request into this inbox. -/
inductive StopVerdict where
  | refuse (msg : String)
  | send (inbox : String)
  deriving Repr, DecidableEq

def stopVerdict (rows : Rows) (id : String) : StopVerdict :=
  match rows.find? (·.1.id == id) with
  | none => .refuse s!"no instance {id}"
  | some (_, false) => .refuse s!"{id} is not running"
  | some (i, true) => .send i.inbox

/-- **A stop request reaches an instance exactly when that instance is listed and running**, and goes to its own inbox. -/
theorem stopVerdict_send_iff (rows : Rows) (id ib : String) :
    stopVerdict rows id = .send ib ↔ ∃ i, rows.find? (·.1.id == id) = some (i, true) ∧ i.inbox = ib := by
  unfold stopVerdict
  split
  · rename_i h; simp [h]
  · rename_i i h; simp [h]
  · rename_i i h; simp [h, eq_comm]

theorem stopVerdict_unknown (rows : Rows) (id : String) (h : ∀ r ∈ rows, r.1.id ≠ id) :
    stopVerdict rows id = .refuse s!"no instance {id}" := by
  have : rows.find? (·.1.id == id) = none := by
    rw [List.find?_eq_none]; intro r hr; simpa using h r hr
  simp [stopVerdict, this]

theorem stopVerdict_stopped (rows : Rows) (id : String) (i : Instance) (h : rows.find? (·.1.id == id) = some (i, false)) :
    stopVerdict rows id = .refuse s!"{id} is not running" := by simp [stopVerdict, h]

/-- Is there an instance with this id (`retire` marks only those)? -/
def known (rows : Rows) (id : String) : Bool := rows.any (·.1.id == id)

theorem known_false_iff (rows : Rows) (id : String) : known rows id = false ↔ ∀ r ∈ rows, r.1.id ≠ id := by
  unfold known
  simp only [List.any_eq_false, Bool.not_eq_true]
  constructor <;> intro h r hr <;> have := h r hr <;> simpa using this

/-- `retire` and `stop` agree on what an unknown id is. -/
theorem stopVerdict_of_unknown (rows : Rows) (id : String) (h : known rows id = false) :
    stopVerdict rows id = .refuse s!"no instance {id}" := stopVerdict_unknown rows id ((known_false_iff rows id).mp h)

/-- The journal `watch` reads for an argument: the journal of the instance with that id, else the argument itself (a path). -/
def journalOf (rows : Rows) (arg : String) : String :=
  match rows.find? (·.1.id == arg) with
  | some (i, _) => i.journal
  | none => arg

theorem journalOf_unknown (rows : Rows) (arg : String) (h : known rows arg = false) : journalOf rows arg = arg := by
  have : rows.find? (·.1.id == arg) = none := by
    rw [List.find?_eq_none]; intro r hr; simpa using (known_false_iff rows arg).mp h r hr
  simp [journalOf, this]

end LungSpec.Instances
