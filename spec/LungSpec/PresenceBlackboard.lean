module

/-! # LungSpec.PresenceBlackboard: typed continuous presence & Postgres blackboard specification (I-21 D4)

Unwired specification (branch by abstraction, decision 0081): formalizes the typed domain model,
validation, optimistic compare-and-swap (CAS) versioning, and expiry/visibility invariants for
`lung.presence_sessions` and `lung.blackboard_entries` (`pool/migrations/0047_presence_blackboard.json`).

Generic: names no host, project, person, network address, or forge.

## Covered invariants
* **Closed enumerations (`PresenceStatus`, `PresenceMode`, `BlackboardKind`):**
  every string parser fails closed (`none` on unknown values) and round-trips with `asString`.
* **Presence heartbeat & expiry (`heartbeat`, `isPresenceLive`, `presence_ended_never_live`,
  `presence_expired_never_live`, `heartbeat_ended_sets_expiry`):**
  ended sessions and past-expiry sessions are never live; ending a session always clamps
  `expiresAtMs := some nowMs` regardless of `ttlMs`.
* **Blackboard CAS & versioning (`writeEntry`, `blackboard_write_fresh_version_one`,
  `blackboard_write_cas_mismatch_refused`, `blackboard_write_cas_increments_version`,
  `blackboard_write_preserves_other_entries`):**
  a fresh key starts at `version = 1`; an `expectedVersion` mismatch fails closed with
  `WriteRefusal.versionConflict expected actual` and leaves the board unchanged; a matching CAS
  write strictly increments `version` by 1 and leaves all other `(scopeKey, entryKey)` entries untouched.
* **Blackboard visibility (`isEntryLive`, `blackboard_expired_hidden`):**
  expired entries (`expiresAtMs = some exp` with `exp ≤ nowMs`) are never returned by `readEntries`.

Every conditional theorem has a concrete non-vacuity witness beside it.
-/

@[expose] public section

namespace LungSpec.PresenceBlackboard

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Closed enumerations (`pool/migrations/0047_presence_blackboard.json`) -/

/-- Lifecycle status of a continuous presence session. -/
inductive PresenceStatus where
  | active
  | idle
  | paused
  | ended
  deriving DecidableEq, Repr

/-- Role/mode of a participant in a presence session. -/
inductive PresenceMode where
  | companion
  | steward
  | worker
  | observer
  deriving DecidableEq, Repr

/-- Typed kind of a blackboard entry. -/
inductive BlackboardKind where
  | note
  | focus
  | status
  | context
  | handoff
  | alert
  | artifact
  deriving DecidableEq, Repr

/-- Canonical wire string for `PresenceStatus`. -/
def PresenceStatus.asString : PresenceStatus → String
  | .active => "active"
  | .idle => "idle"
  | .paused => "paused"
  | .ended => "ended"

/-- Parse `PresenceStatus` from wire text (fail closed on unknown values). -/
def PresenceStatus.ofString? (s : String) : Option PresenceStatus :=
  if s == "active" then some .active
  else if s == "idle" then some .idle
  else if s == "paused" then some .paused
  else if s == "ended" then some .ended
  else none

/-- Canonical wire string for `PresenceMode`. -/
def PresenceMode.asString : PresenceMode → String
  | .companion => "companion"
  | .steward => "steward"
  | .worker => "worker"
  | .observer => "observer"

/-- Parse `PresenceMode` from wire text (fail closed on unknown values). -/
def PresenceMode.ofString? (s : String) : Option PresenceMode :=
  if s == "companion" then some .companion
  else if s == "steward" then some .steward
  else if s == "worker" then some .worker
  else if s == "observer" then some .observer
  else none

/-- Canonical wire string for `BlackboardKind`. -/
def BlackboardKind.asString : BlackboardKind → String
  | .note => "note"
  | .focus => "focus"
  | .status => "status"
  | .context => "context"
  | .handoff => "handoff"
  | .alert => "alert"
  | .artifact => "artifact"

/-- Parse `BlackboardKind` from wire text (fail closed on unknown values). -/
def BlackboardKind.ofString? (s : String) : Option BlackboardKind :=
  if s == "note" then some .note
  else if s == "focus" then some .focus
  else if s == "status" then some .status
  else if s == "context" then some .context
  else if s == "handoff" then some .handoff
  else if s == "alert" then some .alert
  else if s == "artifact" then some .artifact
  else none

/-! ## Presence sessions & heartbeat/expiry semantics -/

/-- Typed presence session record corresponding to `lung.presence_sessions`. -/
structure PresenceSession where
  sessionId : String
  actorKey : String
  project : Option String := none
  channel : String := "web"
  status : PresenceStatus := .active
  mode : PresenceMode := .companion
  summary : String := ""
  lastHeartbeatAtMs : Nat
  expiresAtMs : Option Nat := none
  deriving DecidableEq, Repr

/-- Typed input to `heartbeat`. -/
structure HeartbeatInput where
  sessionId : String
  actorKey : String
  project : Option String := none
  channel : String := "web"
  status : PresenceStatus := .active
  mode : PresenceMode := .companion
  summary : String := ""
  ttlMs : Option Nat := none
  deriving DecidableEq, Repr

/-- Refusal reasons for `heartbeat`. -/
inductive PresenceRefusal where
  | emptySessionId
  | emptyActorKey
  deriving DecidableEq, Repr

/-- Compute `expiresAtMs` for a heartbeat at `nowMs`. Ended sessions expire immediately at `nowMs`. -/
def computePresenceExpiry (status : PresenceStatus) (nowMs : Nat) (ttlMs : Option Nat) : Option Nat :=
  match status with
  | .ended => some nowMs
  | _ =>
    match ttlMs with
    | some ttl => if ttl > 0 then some (nowMs + ttl) else none
    | none => none

/-- Whether a presence session is currently live at `nowMs` (not ended and not expired). -/
def isPresenceLive (nowMs : Nat) (s : PresenceSession) : Bool :=
  s.status != .ended &&
    match s.expiresAtMs with
    | none => true
    | some exp => nowMs < exp

/-- Pure presence heartbeat upsert over a list of sessions keyed by `(sessionId, actorKey)`. -/
def heartbeat (sessions : List PresenceSession) (nowMs : Nat) (inp : HeartbeatInput) :
    Except PresenceRefusal (PresenceSession × List PresenceSession) :=
  if inp.sessionId.isEmpty then .error .emptySessionId
  else if inp.actorKey.isEmpty then .error .emptyActorKey
  else
    let exp := computePresenceExpiry inp.status nowMs inp.ttlMs
    let existing := sessions.find? (fun s => s.sessionId == inp.sessionId && s.actorKey == inp.actorKey)
    let nextSummary :=
      if inp.summary.isEmpty then
        match existing with
        | some prev => prev.summary
        | none => ""
      else inp.summary
    let nextProject :=
      match inp.project with
      | some p => some p
      | none => existing.bind (·.project)
    let next : PresenceSession :=
      { sessionId := inp.sessionId
      , actorKey := inp.actorKey
      , project := nextProject
      , channel := inp.channel
      , status := inp.status
      , mode := inp.mode
      , summary := nextSummary
      , lastHeartbeatAtMs := nowMs
      , expiresAtMs := exp }
    let rest := sessions.filter (fun s => !(s.sessionId == inp.sessionId && s.actorKey == inp.actorKey))
    .ok (next, next :: rest)

/-- Filter live presence sessions at `nowMs` (or all if `includeEnded = true`). -/
def listPresence (sessions : List PresenceSession) (nowMs : Nat) (includeEnded : Bool := false) :
    List PresenceSession :=
  if includeEnded then sessions
  else sessions.filter (isPresenceLive nowMs)

/-! ## Blackboard entries, CAS versioning & visibility -/

/-- Unique composite key `(scopeKey, entryKey)` for `lung.blackboard_entries`. -/
structure EntryKey where
  scopeKey : String
  entryKey : String
  deriving DecidableEq, Repr

/-- Typed blackboard entry corresponding to `lung.blackboard_entries`. -/
structure BlackboardEntry where
  scopeKey : String
  entryKey : String
  kind : BlackboardKind := .note
  summary : String := ""
  author : String := "companion"
  sessionId : Option String := none
  project : Option String := none
  version : Nat := 1
  expiresAtMs : Option Nat := none
  updatedAtMs : Nat
  deriving DecidableEq, Repr

def BlackboardEntry.key (e : BlackboardEntry) : EntryKey :=
  ⟨e.scopeKey, e.entryKey⟩

/-- Typed input for `writeEntry`. -/
structure WriteInput where
  scopeKey : String
  entryKey : String
  kind : BlackboardKind := .note
  summary : String := ""
  author : String := "companion"
  sessionId : Option String := none
  project : Option String := none
  expectedVersion : Option Nat := none
  ttlMs : Option Nat := none
  deriving DecidableEq, Repr

/-- Fail-closed refusal reasons for `writeEntry`. -/
inductive WriteRefusal where
  | emptyScopeKey
  | emptyEntryKey
  | versionConflict (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Compute `expiresAtMs` for a blackboard entry at `nowMs`. -/
def computeEntryExpiry (nowMs : Nat) (ttlMs : Option Nat) : Option Nat :=
  match ttlMs with
  | some ttl => if ttl > 0 then some (nowMs + ttl) else none
  | none => none

/-- Whether a blackboard entry is visible (unexpired) at `nowMs`. -/
def isEntryLive (nowMs : Nat) (e : BlackboardEntry) : Bool :=
  match e.expiresAtMs with
  | none => true
  | some exp => nowMs < exp

/-- Build the updated `BlackboardEntry` and new board list for an accepted write. -/
def applyWrite (board : List BlackboardEntry) (nowMs : Nat) (inp : WriteInput)
    (existing : Option BlackboardEntry) : BlackboardEntry × List BlackboardEntry :=
  let k : EntryKey := ⟨inp.scopeKey, inp.entryKey⟩
  let nextVer := match existing with | some e => e.version + 1 | none => 1
  let next : BlackboardEntry :=
    { scopeKey := inp.scopeKey
    , entryKey := inp.entryKey
    , kind := inp.kind
    , summary := inp.summary
    , author := if inp.author.isEmpty then "companion" else inp.author
    , sessionId := inp.sessionId.orElse (fun _ => existing.bind (·.sessionId))
    , project := inp.project.orElse (fun _ => existing.bind (·.project))
    , version := nextVer
    , expiresAtMs := computeEntryExpiry nowMs inp.ttlMs
    , updatedAtMs := nowMs }
  let rest := board.filter (fun e => e.key != k)
  (next, next :: rest)

/-- Pure blackboard write with optimistic CAS (`expectedVersion`) and monotonic version increment. -/
def writeEntry (board : List BlackboardEntry) (nowMs : Nat) (inp : WriteInput) :
    Except WriteRefusal (BlackboardEntry × List BlackboardEntry) :=
  if inp.scopeKey.isEmpty then .error .emptyScopeKey
  else if inp.entryKey.isEmpty then .error .emptyEntryKey
  else
    let k : EntryKey := ⟨inp.scopeKey, inp.entryKey⟩
    let existing := board.find? (fun e => e.key == k)
    let curVer := match existing with | some e => e.version | none => 0
    match inp.expectedVersion with
    | some expVer =>
      if curVer == expVer then .ok (applyWrite board nowMs inp existing)
      else .error (.versionConflict expVer curVer)
    | none => .ok (applyWrite board nowMs inp existing)

/-- Read live (non-expired) blackboard entries optionally filtered by `scopeKey`, `entryKey`, `kind`. -/
def readEntries (board : List BlackboardEntry) (nowMs : Nat)
    (scopeKey : Option String := none) (entryKey : Option String := none)
    (kind : Option BlackboardKind := none) : List BlackboardEntry :=
  board.filter fun e =>
    isEntryLive nowMs e &&
    (match scopeKey with | none => true | some sk => e.scopeKey == sk) &&
    (match entryKey with | none => true | some ek => e.entryKey == ek) &&
    (match kind with | none => true | some kd => e.kind == kd)

/-! ## Theorems -/

/-- Round-trip: every `PresenceStatus` parses back from its wire string. -/
theorem presenceStatus_roundtrip (s : PresenceStatus) :
    PresenceStatus.ofString? s.asString = some s := by
  cases s <;> rfl

/-- Round-trip: every `PresenceMode` parses back from its wire string. -/
theorem presenceMode_roundtrip (m : PresenceMode) :
    PresenceMode.ofString? m.asString = some m := by
  cases m <;> rfl

/-- Round-trip: every `BlackboardKind` parses back from its wire string. -/
theorem blackboardKind_roundtrip (k : BlackboardKind) :
    BlackboardKind.ofString? k.asString = some k := by
  cases k <;> rfl

/-- An `ended` presence session is never live at any timestamp. -/
theorem presence_ended_never_live (nowMs : Nat) (s : PresenceSession) (h : s.status = .ended) :
    isPresenceLive nowMs s = false := by
  simp [isPresenceLive, h]

/-- Witness: an `ended` session is not live even with a future `expiresAtMs`. -/
example : isPresenceLive 1000
    { sessionId := "s1", actorKey := "companion", status := .ended,
      lastHeartbeatAtMs := 900, expiresAtMs := some 5000 } = false :=
  presence_ended_never_live 1000 _ rfl

/-- An expired presence session (`exp ≤ nowMs`) is never live. -/
theorem presence_expired_never_live (nowMs exp : Nat) (s : PresenceSession)
    (hexp : s.expiresAtMs = some exp) (hle : exp ≤ nowMs) :
    isPresenceLive nowMs s = false := by
  have hlt : ¬(nowMs < exp) := Nat.not_lt.mpr hle
  simp [isPresenceLive, hexp, hlt]

/-- Witness: a session whose `expiresAtMs` has passed is not live. -/
example : isPresenceLive 2000
    { sessionId := "s1", actorKey := "companion", status := .active,
      lastHeartbeatAtMs := 1000, expiresAtMs := some 1500 } = false :=
  presence_expired_never_live 2000 1500 _ rfl (by decide)

/-- Ending a presence session via `heartbeat` always clamps `expiresAtMs` to `some nowMs` regardless of `ttlMs`. -/
theorem heartbeat_ended_sets_expiry (sessions : List PresenceSession) (nowMs : Nat)
    (inp : HeartbeatInput) (res : PresenceSession) (next : List PresenceSession)
    (hst : inp.status = .ended)
    (hok : heartbeat sessions nowMs inp = .ok (res, next)) :
    res.expiresAtMs = some nowMs := by
  unfold heartbeat at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, _⟩ := hok
      simp [computePresenceExpiry, hst]

/-- Witness: ending a session with `ttlMs := some 60000` still sets `expiresAtMs = some nowMs`. -/
example :
    (heartbeat [] 5000 { sessionId := "s1", actorKey := "companion", status := .ended, ttlMs := some 60000 }).map
      (fun p => p.1.expiresAtMs) = .ok (some 5000) := by decide

/-- A fresh blackboard key (not yet on `board`) written with `expectedVersion := none` starts at `version = 1`. -/
theorem blackboard_write_fresh_version_one (board : List BlackboardEntry) (nowMs : Nat)
    (inp : WriteInput) (res : BlackboardEntry) (next : List BlackboardEntry)
    (hnone : board.find? (fun e => e.key == ⟨inp.scopeKey, inp.entryKey⟩) = none)
    (hver : inp.expectedVersion = none)
    (hok : writeEntry board nowMs inp = .ok (res, next)) :
    res.version = 1 := by
  unfold writeEntry at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · rw [hver] at hok
      simp only [Except.ok.injEq, applyWrite, hnone, Prod.mk.injEq] at hok
      obtain ⟨rfl, _⟩ := hok
      rfl

/-- Witness: fresh write starts at `version = 1`. -/
example :
    (writeEntry [] 1000 { scopeKey := "proj:1", entryKey := "focus", summary := "ship D4" }).map
      (fun p => p.1.version) = .ok 1 := by decide

/-- An `expectedVersion` mismatch fails closed with `WriteRefusal.versionConflict`. -/
theorem blackboard_write_cas_mismatch_refused (board : List BlackboardEntry) (nowMs : Nat)
    (inp : WriteInput) (expVer : Nat)
    (hscope : inp.scopeKey.isEmpty = false)
    (hentry : inp.entryKey.isEmpty = false)
    (hver : inp.expectedVersion = some expVer)
    (hne : (match board.find? (fun e => e.key == ⟨inp.scopeKey, inp.entryKey⟩) with
            | some e => e.version | none => 0) ≠ expVer) :
    writeEntry board nowMs inp =
      .error (.versionConflict expVer
        (match board.find? (fun e => e.key == ⟨inp.scopeKey, inp.entryKey⟩) with
         | some e => e.version | none => 0)) := by
  unfold writeEntry
  simp [hscope, hentry, hver, hne]

/-- Witness: CAS mismatch against an entry at `version = 1` with `expectedVersion := some 2` fails closed. -/
example :
    writeEntry [{ scopeKey := "proj:1", entryKey := "focus", version := 1, updatedAtMs := 100 }]
      200 { scopeKey := "proj:1", entryKey := "focus", expectedVersion := some 2 } =
    .error (.versionConflict 2 1) := by decide

/-- A matching CAS write against an existing entry at `prev.version` strictly increments `version` to `prev.version + 1`. -/
theorem blackboard_write_cas_increments_version (board : List BlackboardEntry) (nowMs : Nat)
    (inp : WriteInput) (prev res : BlackboardEntry) (next : List BlackboardEntry)
    (hfound : board.find? (fun e => e.key == ⟨inp.scopeKey, inp.entryKey⟩) = some prev)
    (hver : inp.expectedVersion = some prev.version)
    (hok : writeEntry board nowMs inp = .ok (res, next)) :
    res.version = prev.version + 1 := by
  unfold writeEntry at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · rw [hver] at hok
      simp only [hfound, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, applyWrite, Prod.mk.injEq] at hok
      obtain ⟨rfl, _⟩ := hok
      rfl

/-- Witness: matching CAS write increments `version` from 1 to 2. -/
example :
    (writeEntry [{ scopeKey := "proj:1", entryKey := "focus", version := 1, updatedAtMs := 100 }]
      200 { scopeKey := "proj:1", entryKey := "focus", expectedVersion := some 1, summary := "updated" }).map
      (fun p => p.1.version) = .ok 2 := by decide

/-- Writing key `k` preserves every existing entry on `board` with a different composite key. -/
theorem blackboard_write_preserves_other_entries (board : List BlackboardEntry) (nowMs : Nat)
    (inp : WriteInput) (res other : BlackboardEntry) (next : List BlackboardEntry)
    (hok : writeEntry board nowMs inp = .ok (res, next))
    (hin : other ∈ board)
    (hdiff : other.key ≠ ⟨inp.scopeKey, inp.entryKey⟩) :
    other ∈ next := by
  unfold writeEntry at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hver : inp.expectedVersion with
      | none =>
        rw [hver] at hok
        simp only [Except.ok.injEq, applyWrite, Prod.mk.injEq] at hok
        obtain ⟨_, rfl⟩ := hok
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hin, by simp [hdiff]⟩)
      | some expVer =>
        rw [hver] at hok
        dsimp only at hok
        by_cases hcas : (match List.find? (fun e => e.key == ⟨inp.scopeKey, inp.entryKey⟩) board with
            | some e => e.version | none => 0) = expVer
        · simp only [hcas, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, applyWrite, Prod.mk.injEq] at hok
          obtain ⟨_, rfl⟩ := hok
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hin, by simp [hdiff]⟩)
        · simp only [beq_iff_eq, hcas, ↓reduceIte] at hok
          cases hok

/-- Witness: writing `"focus"` preserves `"handoff"` in the same scope. -/
example :
    let other : BlackboardEntry := { scopeKey := "proj:1", entryKey := "handoff", version := 3, updatedAtMs := 50 }
    ∃ res next,
      writeEntry [other] 200 { scopeKey := "proj:1", entryKey := "focus", summary := "new" } = .ok (res, next) ∧
      other ∈ next := by
  refine ⟨_, _, rfl, ?_⟩
  decide

/-- An expired blackboard entry (`exp ≤ nowMs`) is never returned by `readEntries`. -/
theorem blackboard_expired_hidden (board : List BlackboardEntry) (nowMs exp : Nat)
    (sk ek : Option String) (kd : Option BlackboardKind) (e : BlackboardEntry)
    (hexp : e.expiresAtMs = some exp) (hle : exp ≤ nowMs) :
    e ∉ readEntries board nowMs sk ek kd := by
  intro hmem
  have hfilt := (List.mem_filter.mp hmem).2
  have hlt : ¬(nowMs < exp) := Nat.not_lt.mpr hle
  simp [isEntryLive, hexp, hlt] at hfilt

/-- Witness: an expired blackboard entry is hidden from `readEntries`. -/
example :
    let expired : BlackboardEntry :=
      { scopeKey := "proj:1", entryKey := "focus", version := 1, expiresAtMs := some 150, updatedAtMs := 100 }
    expired ∉ readEntries [expired] 200 (some "proj:1") none none := by
  decide

end LungSpec.PresenceBlackboard
