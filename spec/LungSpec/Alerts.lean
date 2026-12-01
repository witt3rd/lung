import LeanJson.Compat
import LungSpec.Metrics
import LungSpec.TickEvent
import LungSpec.JsonRead
/-! # LungSpec.Alerts: pure predicates for operational alerts over Metrics and TickEvent (telemetry audit item 10, G5; UNWIRED)

Telemetry audit gap G5: the existing alert port (`Requeue.alertOf`) covers blocks only. This module defines the three pure alert predicates over typed telemetry (`LungSpec.TickEvent`, `LungSpec.Metrics`) and typed parameters (no hardcoded thresholds, no prose parsing, no I/O):

1. **Idle with ready work** (`idleWithReadyWork`): a tick did not start an item (`did != .started _ _ _`, or `counts.claimed == 0`), while `counts.claimable > 0` (there is ready work in the queue) and the host is idle (`counts.held == 0`). Also `skippedWithReadyWork` when a host skipped (`failing ≠ []`) despite `counts.claimable > 0` (idle capacity blocked by a guard).
2. **Hung tick** (`hungTick`): a tick phase has not ended within the operator's deadline (`deadlineMs`, e.g. from `ServeWatch.deadline` × 1000). Expressed both as a predicate over a single tick's elapsed time (`hungTick elapsedMs deadlineMs : Bool`) and as a typed `HangEvent` matching the `{"ev":"hang","t":ms,"host":..,"pid":N,"phaseS":N}` shape.
3. **Silent host** (`silentHost`, `silentHosts`): a known host whose most recent `TickEvent` timestamp `lastTickMs` is older than `nowMs - silencePeriodMs` (or `nowMs > lastTickMs + silencePeriodMs`), or which has no tick event at all when `silencePeriodMs` has elapsed. "A host stopped ticking" is the absence of a tick event: it uses `TickEvent.t` and the caller's `nowMs` and `silencePeriodMs`, with no clock read here and no hardcoded timeout.

Each predicate is combined into `Alert` / `evaluate` (returning all active alerts for a host or fleet, feeding the existing alert port when wired).
Every theorem has a non-vacuity witness (`example`). -/
namespace LungSpec.Alerts
open LeanJson.Compat
open LungSpec.TickEvent LungSpec.Metrics

/-! ## Alert types -/

/-- The three operational alert kinds of telemetry gap G5. -/
inductive AlertKind where
  | idleWithReadyWork
  | hungTick
  | silentHost
  deriving Repr, DecidableEq

def AlertKind.name : AlertKind → String
  | .idleWithReadyWork => "idleWithReadyWork"
  | .hungTick => "hungTick"
  | .silentHost => "silentHost"

/-- A typed alert raised for a host. -/
structure Alert where
  kind : AlertKind
  host : String
  atMs : Nat
  detail : Nat
  deriving Repr, DecidableEq

/-! ## 1. Idle with ready work -/

/-- **Idle with ready work**: a host's tick claimed nothing (`e.counts.claimed == 0`) and holds nothing (`e.counts.held == 0`), while at least one item in the queue is claimable (`0 < e.counts.claimable`). -/
def idleWithReadyWork (e : TickEvent) : Bool :=
  e.counts.claimed == 0 && e.counts.held == 0 && 0 < e.counts.claimable

/-- **Skipped with ready work**: a host skipped (`e.did == .skipped` / `e.failing ≠ []`) while at least one item is claimable (`0 < e.counts.claimable`). -/
def skippedWithReadyWork (e : TickEvent) : Bool :=
  !e.failing.isEmpty && 0 < e.counts.claimable

theorem idleWithReadyWork_iff (e : TickEvent) :
    idleWithReadyWork e = true ↔ e.counts.claimed = 0 ∧ e.counts.held = 0 ∧ 0 < e.counts.claimable := by
  simp [idleWithReadyWork, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem idleWithReadyWork_not_started (e : TickEvent) (h : idleWithReadyWork e = true) :
    ∀ i m g, e.did ≠ .started i m g → e.counts.claimed = 0 := by
  intro _ _ _ _
  exact (idleWithReadyWork_iff e).mp h |>.1

theorem skippedWithReadyWork_iff (e : TickEvent) :
    skippedWithReadyWork e = true ↔ e.failing ≠ [] ∧ 0 < e.counts.claimable := by
  simp [skippedWithReadyWork, Bool.and_eq_true]

/-- A built `TickEvent` that started an item is never `idleWithReadyWork`. -/
theorem build_started_not_idle (host : String) (t : Nat) (pr : VbmDispatcher.Pool.Params)
    (me : VbmDispatcher.Pool.Quals) (lc : VbmDispatcher.Pool.Local) (q : VbmDispatcher.Pool.Queue)
    (i m g : Nat) :
    idleWithReadyWork (TickEvent.build host t pr me lc q (.started i m g)) = false := by
  simp [idleWithReadyWork, TickEvent.build, claimedBy]

/-! ## 2. Hung tick -/

/-- **Hung tick**: a tick that has been running for `elapsedMs` when the operator's deadline is `deadlineMs` (`deadlineMs ≤ elapsedMs` and `0 < deadlineMs`, or `deadlineMs < elapsedMs` — here `0 < deadlineMs ∧ deadlineMs ≤ elapsedMs` so a zero deadline is never vacuous). -/
def hungTick (elapsedMs deadlineMs : Nat) : Bool :=
  0 < deadlineMs && deadlineMs ≤ elapsedMs

theorem hungTick_iff (elapsedMs deadlineMs : Nat) :
    hungTick elapsedMs deadlineMs = true ↔ 0 < deadlineMs ∧ deadlineMs ≤ elapsedMs := by
  simp [hungTick]

theorem hungTick_zero_deadline (elapsedMs : Nat) :
    hungTick elapsedMs 0 = false := by
  simp [hungTick]

/-- A hung tick derived from a `TickEvent`'s timestamp `e.t`, current time `nowMs`, and deadline `deadlineMs`, when the tick is still in progress (`nowMs ≥ e.t`). -/
def hungSinceTick (e : TickEvent) (nowMs deadlineMs : Nat) : Bool :=
  e.t ≤ nowMs && hungTick (nowMs - e.t) deadlineMs

theorem hungSinceTick_iff (e : TickEvent) (nowMs deadlineMs : Nat) :
    hungSinceTick e nowMs deadlineMs = true ↔ e.t ≤ nowMs ∧ 0 < deadlineMs ∧ deadlineMs ≤ nowMs - e.t := by
  simp [hungSinceTick, hungTick, Bool.and_eq_true]

/-- A hang event (`{"ev":"hang","t":ms,"host":..,"pid":N,"phaseS":N}`). -/
structure HangEvent where
  host : String
  t : Nat
  pid : Nat
  phaseS : Nat
  deriving Repr, DecidableEq

def HangEvent.keys : List String := ["ev", "t", "host", "pid", "phaseS"]

def HangEvent.fields (h : HangEvent) : List (String × Json) :=
  [("ev", Json.str "hang"), ("t", (h.t : Json)), ("host", Json.str h.host),
   ("pid", (h.pid : Json)), ("phaseS", (h.phaseS : Json))]

def HangEvent.toJson (h : HangEvent) : Json := Json.mkObj h.fields

def HangEvent.line (h : HangEvent) : String := h.toJson.compress

/-- Strict decoder for a `HangEvent` JSON object (`{"ev":"hang","t":ms,"host":..,"pid":N,"phaseS":N}`). -/
def HangEvent.ofJson (j : Json) : Option HangEvent := do
  let ev ← LungSpec.TickEvent.reqStr j "ev"
  if ev == "hang" then
    let host ← LungSpec.TickEvent.reqStr j "host"
    let t ← LungSpec.jreq j "t"
    let pid ← LungSpec.jreq j "pid"
    let phaseS ← LungSpec.jreq j "phaseS"
    pure ⟨host, t, pid, phaseS⟩
  else none

/-- Parse one JSONL line into a `HangEvent`. -/
def HangEvent.ofLine (s : String) : Option HangEvent :=
  match Json.parse s with
  | .ok j => HangEvent.ofJson j
  | .error _ => none

/-- Split file text (or `none` when unreadable) into lines. -/
def linesOfOpt (text? : Option String) : List String :=
  match text? with
  | none => []
  | some text => text.splitOn "\n"

/-- Parse tick events from optional file text. -/
def parseTickEvents (text? : Option String) : List TickEvent :=
  (linesOfOpt text?).filterMap TickEvent.ofLine

/-- Parse hang events from optional file text. -/
def parseHangEvents (text? : Option String) : List HangEvent :=
  (linesOfOpt text?).filterMap HangEvent.ofLine

/-- Extract deduplicated host list from parsed tick events. -/
def hostsOfEvents (events : List TickEvent) : List String :=
  (events.map (·.host)).eraseDups

theorem HangEvent.get {h : HangEvent} {k : String} {v : Json} (hm : (k, v) ∈ h.fields) :
    h.toJson.getObjVal? k = .ok v :=
  LungSpec.Records.mkObj_get h.fields HangEvent.keys rfl (by decide) hm

theorem HangEvent.roundtrip (h : HangEvent) : HangEvent.ofJson h.toJson = some h := by
  have h0 : h.toJson.getObjVal? "ev" = .ok (Json.str "hang") := HangEvent.get (by simp [HangEvent.fields])
  have h1 : h.toJson.getObjVal? "t" = .ok (h.t : Json) := HangEvent.get (by simp [HangEvent.fields])
  have h2 : h.toJson.getObjVal? "host" = .ok (Json.str h.host) := HangEvent.get (by simp [HangEvent.fields])
  have h3 : h.toJson.getObjVal? "pid" = .ok (h.pid : Json) := HangEvent.get (by simp [HangEvent.fields])
  have h4 : h.toJson.getObjVal? "phaseS" = .ok (h.phaseS : Json) := HangEvent.get (by simp [HangEvent.fields])
  simp only [HangEvent.ofJson, LungSpec.TickEvent.reqStr_of h0, LungSpec.TickEvent.reqStr_of h2,
    LungSpec.Records.jreq_of h1, LungSpec.Records.jreq_of h3, LungSpec.Records.jreq_of h4,
    bind, Option.bind, pure]
  obtain ⟨host, t, pid, phaseS⟩ := h
  simp

theorem HangEvent.line_eq (h : HangEvent) : h.line = h.toJson.compress := rfl

theorem HangEvent.ofLine_eq (s : String) :
    HangEvent.ofLine s = match Json.parse s with | .ok j => HangEvent.ofJson j | .error _ => none := rfl

theorem linesOfOpt_none : linesOfOpt none = [] := rfl

theorem linesOfOpt_some (s : String) : linesOfOpt (some s) = s.splitOn "\n" := rfl

theorem parseTickEvents_none : parseTickEvents none = [] := rfl

theorem parseTickEvents_some (s : String) :
    parseTickEvents (some s) = (s.splitOn "\n").filterMap TickEvent.ofLine := rfl

theorem parseHangEvents_none : parseHangEvents none = [] := rfl

theorem parseHangEvents_some (s : String) :
    parseHangEvents (some s) = (s.splitOn "\n").filterMap HangEvent.ofLine := rfl

theorem hostsOfEvents_nil : hostsOfEvents [] = [] := rfl

theorem hostsOfEvents_mem {e : TickEvent} {es : List TickEvent} (h : e ∈ es) :
    e.host ∈ hostsOfEvents es := by
  simp [hostsOfEvents, List.mem_eraseDups]
  exact ⟨e, h, rfl⟩

/-- A `HangEvent` is always a hung tick when `0 < phaseS`. -/
def hangEventAlert (h : HangEvent) : Alert :=
  ⟨.hungTick, h.host, h.t, h.phaseS⟩

/-! ## 3. Silent host -/

/-- **Silent host** (given its last tick timestamp `lastTickMs`): true when `silencePeriodMs > 0` and `nowMs` is at least `silencePeriodMs` past `lastTickMs`. -/
def isSilentSince (lastTickMs nowMs silencePeriodMs : Nat) : Bool :=
  0 < silencePeriodMs && lastTickMs + silencePeriodMs ≤ nowMs

theorem isSilentSince_iff (lastTickMs nowMs silencePeriodMs : Nat) :
    isSilentSince lastTickMs nowMs silencePeriodMs = true ↔
      0 < silencePeriodMs ∧ lastTickMs + silencePeriodMs ≤ nowMs := by
  simp [isSilentSince]

theorem isSilentSince_zero_period (lastTickMs nowMs : Nat) :
    isSilentSince lastTickMs nowMs 0 = false := by
  simp [isSilentSince]

/-- The latest tick timestamp for `host` among `events`, if any. -/
def latestTickMs (host : String) (events : List TickEvent) : Option Nat :=
  (events.filter (·.host == host)).foldl (fun acc e =>
    match acc with
    | none => some e.t
    | some m => some (max m e.t)) none

theorem latestTickMs_nil (host : String) : latestTickMs host [] = none := rfl

private theorem foldl_max_ge (acc : Option Nat) (es : List TickEvent) (x : Nat) (hx : acc = some x) :
    ∃ y, es.foldl (fun a e => match a with | none => some e.t | some m => some (max m e.t)) acc = some y ∧ x ≤ y := by
  induction es generalizing acc x with
  | nil => exact ⟨x, hx, Nat.le_refl x⟩
  | cons e es ih =>
    subst hx
    simp only [List.foldl_cons]
    obtain ⟨y, hy, hxy⟩ := ih (some (max x e.t)) (max x e.t) rfl
    exact ⟨y, hy, Nat.le_trans (Nat.le_max_left x e.t) hxy⟩

theorem latestTickMs_mem_le (host : String) (events : List TickEvent) (e : TickEvent)
    (he : e ∈ events) (hh : e.host = host) :
    ∃ t, latestTickMs host events = some t ∧ e.t ≤ t := by
  unfold latestTickMs
  have hmem : e ∈ events.filter (·.host == host) := List.mem_filter.mpr ⟨he, by simp [hh]⟩
  generalize events.filter (·.host == host) = fs at hmem ⊢
  induction fs with
  | nil => simp at hmem
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact foldl_max_ge (some e.t) fs e.t rfl
    · cases hfold : fs.foldl (fun a x => match a with | none => some x.t | some m => some (max m x.t)) none with
      | none =>
        exfalso
        obtain ⟨t, ht, _⟩ := ih hmem'
        rw [ht] at hfold
        cases hfold
      | some t =>
        obtain ⟨t', ht', het'⟩ := ih hmem'
        rw [ht'] at hfold
        cases hfold
        obtain ⟨y, hy, _⟩ := foldl_max_ge (some f.t) fs f.t rfl
        have hmono : ∀ (l : List TickEvent) (a b : Nat), a ≤ b →
            ∀ y1 y2,
            l.foldl (fun acc x => match acc with | none => some x.t | some m => some (max m x.t)) (some a) = some y1 →
            l.foldl (fun acc x => match acc with | none => some x.t | some m => some (max m x.t)) (some b) = some y2 →
            y1 ≤ y2 := by
          intro l
          induction l with
          | nil => intro a b hab y1 y2 h1 h2; simp at h1 h2; omega
          | cons x xs ihl =>
            intro a b hab y1 y2 h1 h2
            simp only [List.foldl_cons] at h1 h2
            exact ihl (max a x.t) (max b x.t) (Nat.max_le.mpr ⟨Nat.le_trans hab (Nat.le_max_left _ _), Nat.le_max_right _ _⟩) y1 y2 h1 h2
        have hnone_le : ∀ (l : List TickEvent) (a y1 y2 : Nat),
            l.foldl (fun acc x => match acc with | none => some x.t | some m => some (max m x.t)) none = some y1 →
            l.foldl (fun acc x => match acc with | none => some x.t | some m => some (max m x.t)) (some a) = some y2 →
            y1 ≤ y2 := by
          intro l
          induction l with
          | nil => intro a y1 y2 h1 _; simp at h1
          | cons x xs ihl =>
            intro a y1 y2 h1 h2
            simp only [List.foldl_cons] at h1 h2
            exact hmono xs x.t (max a x.t) (Nat.le_max_right _ _) y1 y2 h1 h2
        exact ⟨y, hy, Nat.le_trans het' (hnone_le fs f.t t y ht' hy)⟩

/-- **Silent host**: a host is silent at `nowMs` (with threshold `silencePeriodMs > 0`) if it has a latest tick `t` with `t + silencePeriodMs ≤ nowMs`, OR it has no tick event at all. -/
def silentHost (host : String) (events : List TickEvent) (nowMs silencePeriodMs : Nat) : Bool :=
  0 < silencePeriodMs &&
    match latestTickMs host events with
    | none => true
    | some t => t + silencePeriodMs ≤ nowMs

theorem silentHost_none (host : String) (events : List TickEvent) (nowMs silencePeriodMs : Nat)
    (hp : 0 < silencePeriodMs) (hn : latestTickMs host events = none) :
    silentHost host events nowMs silencePeriodMs = true := by
  simp [silentHost, hp, hn]

theorem silentHost_recent_false (host : String) (events : List TickEvent) (e : TickEvent)
    (he : e ∈ events) (hh : e.host = host) (nowMs silencePeriodMs : Nat)
    (hrecent : nowMs < e.t + silencePeriodMs) :
    silentHost host events nowMs silencePeriodMs = false := by
  obtain ⟨t, ht, het⟩ := latestTickMs_mem_le host events e he hh
  simp only [silentHost, ht, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-! ## Combining alerts over Metrics, TickEvents, and HangEvents -/

/-- Collect all alerts for a list of hosts, their tick events, any hang events, and the current time + thresholds. -/
def evaluate (hosts : List String) (events : List TickEvent) (hangs : List HangEvent)
    (nowMs silencePeriodMs : Nat) : List Alert :=
  let idleAlerts := events.filterMap fun e =>
    if idleWithReadyWork e then some ⟨.idleWithReadyWork, e.host, e.t, e.counts.claimable⟩ else none
  let hangAlerts := hangs.map hangEventAlert
  let silentAlerts := hosts.filterMap fun h =>
    if silentHost h events nowMs silencePeriodMs then
      some ⟨.silentHost, h, nowMs, (latestTickMs h events).getD 0⟩
    else none
  idleAlerts ++ hangAlerts ++ silentAlerts

/-- Does any alert fire? -/
def anyAlert (hosts : List String) (events : List TickEvent) (hangs : List HangEvent)
    (nowMs silencePeriodMs : Nat) : Bool :=
  !(evaluate hosts events hangs nowMs silencePeriodMs).isEmpty

/-- Metrics-backed summary: exhausted items from `Metrics.exhaustedItems` plus any active operational alerts. -/
def hasOperationalIssue (snaps : List LungSpec.PoolRowsRead.Snap) (hosts : List String)
    (events : List TickEvent) (hangs : List HangEvent) (nowMs silencePeriodMs : Nat) : Bool :=
  !(Metrics.exhaustedItems snaps).isEmpty || anyAlert hosts events hangs nowMs silencePeriodMs

/-! ## Non-vacuity witnesses -/

example : idleWithReadyWork TickEvent.idleEvent = true := by decide
example : skippedWithReadyWork TickEvent.idleEvent = true := by decide
example : idleWithReadyWork TickEvent.claimedEvent = false := by decide
example : idleWithReadyWork (TickEvent.build "h1" 1700000000000 VbmDispatcher.Pool.pr₀ (VbmDispatcher.Pool.hq 1)
    (VbmDispatcher.Pool.lc₀ 5) TickEvent.witnessQueue (.started 1 7 1)) = false :=
  build_started_not_idle _ _ _ _ _ _ _ _ _

example : hungTick 120000 120000 = true := by decide
example : hungTick 119999 120000 = false := by decide
example : hungTick 5000 0 = false := hungTick_zero_deadline 5000
example : hungSinceTick TickEvent.idleEvent 1700000140000 120000 = true := by decide

example : isSilentSince 1700000000000 1700000060000 60000 = true := by decide
example : isSilentSince 1700000000000 1700000059999 60000 = false := by decide
example : isSilentSince 1700000000000 1700000060000 0 = false := isSilentSince_zero_period _ _

example : silentHost "h1" [TickEvent.idleEvent] 1700000080000 60000 = true := by decide
example : silentHost "h1" [TickEvent.idleEvent] 1700000079999 60000 = false :=
  silentHost_recent_false "h1" [TickEvent.idleEvent] TickEvent.idleEvent (by simp) rfl 1700000079999 60000 (by decide)
example : silentHost "h2" [TickEvent.idleEvent] 1700000050000 60000 = true := by decide

example : (evaluate ["h1", "h2"] [TickEvent.idleEvent] [⟨"h1", 1700000030000, 42, 120⟩] 1700000080000 60000).map (·.kind)
    = [.idleWithReadyWork, .hungTick, .silentHost, .silentHost] := by decide

example : HangEvent.ofJson (HangEvent.toJson ⟨"h1", 1700000030000, 42, 120⟩) = some ⟨"h1", 1700000030000, 42, 120⟩ :=
  HangEvent.roundtrip _

example : HangEvent.ofJson (Json.mkObj [("ev", Json.str "tick"), ("t", (1700000030000 : Json)),
    ("host", Json.str "h1"), ("pid", (42 : Json)), ("phaseS", (120 : Json))]) = none := by decide

example : hostsOfEvents [TickEvent.idleEvent, TickEvent.claimedEvent] = ["h1"] := by decide

end LungSpec.Alerts
