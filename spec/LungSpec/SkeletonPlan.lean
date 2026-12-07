import LungSpec.Actor
/-! # The plan of `skeleton` and `Lung.Runtime`'s step decisions

`impl/Lung/Skeleton.lean` and `impl/Lung/Runtime.lean` only move bytes and update arrays;
every decision they used to make is here, total and pure:
- CLI / configuration defaults (`defaultActors`, `defaultStewards`, `defaultHops`, `mailboxCap`, `procStatusPath`, `parseActors`)
- topology and ring layout (`topo`, `nextSibling`, `initStub`, `initialMail`)
- stub actor step (`StubState`, `stub`)
- `/proc/self/status` `VmRSS:` parser (`parseRssKB`)
- mail-nonempty dispatch (`whenHasMail`) and output formatting (`reportLines`)
- runtime effect and event dispatch (`pushRefusalSys`, `performStep`, `runOneStep`)

Every definition reachable from `skeleton` is constrained by a theorem in this module,
with non-vacuity witnesses beside conditional theorems. -/
namespace LungSpec.SkeletonPlan

def defaultActors : Nat := 10000
def defaultStewards : Nat := 100
def defaultHops : Nat := 20
def mailboxCap : Nat := 8
def procStatusPath : String := "/proc/self/status"

private def parseDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    if '0' ≤ c ∧ c ≤ '9' then parseDigits (acc * 10 + (c.toNat - '0'.toNat)) cs
    else none

/-- Parse a non-empty ASCII decimal string into a `Nat`. -/
def parseNat (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDigits 0 cs

/-- Parse actor count from CLI arguments; empty args use `defaultActors`. -/
def parseActors : List String → Nat
  | [] => defaultActors
  | s :: _ => match parseNat s with | some n => n | none => 0

/-- Stub actor state. -/
structure StubState where
  next : ActorId   -- next sibling (ring)
  n    : UInt64    -- messages handled
  deriving Inhabited, DecidableEq, Repr

/-- Stub `step`: count, and forward with a decremented hop budget while it lasts. -/
def stub (s : StubState) : Event → StubState × List Effect
  | .deliver e =>
    ({ s with n := s.n + 1 },
     match e.payload with
     | .ref h sz => if h > 0 then [.send s.next (.ref (h - 1) sz)] else []
     | .failure _ => [])
  | .sys _ => (s, [])
  | .cancel => (s, [])

/-- Layout: 0 principal; 1 chief; 2..(1+K) stewards; crew above, round-robin under stewards. -/
def topo (K : Nat) : Topology where
  role a :=
    if a = 0 then some .principal else if a = 1 then some .chief
    else if a ≤ 1 + K then some .steward else some .crew
  parent a :=
    if a = 0 then none else if a = 1 then some 0
    else if a ≤ 1 + K then some 1 else some (2 + (a - (2 + K)) % K)

/-- Next sibling crew of `a` (same steward): `a + K`, wrapping within the same residue class. -/
def nextSibling (K N a : Nat) : Nat :=
  let b := a + K
  if b < N then b else 2 + K + (a - (2 + K)) % K

/-- Initial state for stub actor `a` in an `N`-actor ring with `K` stewards. -/
def initStub (K N a : Nat) : StubState :=
  { next := nextSibling K N a, n := 0 }

/-- Initial mailbox contents for each crew actor. -/
def initialMail : List Envelope :=
  [⟨0, .ref defaultHops 1⟩]

/-- Extract `VmRSS` in kB from `/proc/self/status` text; 0 if absent or non-numeric. -/
def parseRssKB (s : String) : Nat :=
  match (s.splitOn "\n").find? (·.startsWith "VmRSS:") with
  | none => 0
  | some l =>
    let d := (l.drop 6).trimAscii.copy.takeWhile Char.isDigit
    d.toNat?.getD 0

/-- Dispatch on whether `mail` is empty without branching in the caller. -/
def whenHasMail {R : Type} (mail : List Envelope) (act : R) (idle : R) : R :=
  if mail.isEmpty then idle else act

/-- Format the summary lines printed by `skeleton`. -/
def reportLines (N handled base built after : Nat) : List String :=
  [ s!"actors={N} handled={handled}",
    s!"rss_kb base={base} built={built} after_run={after}",
    s!"bytes/actor (built-base)={(built - base) * 1024 / N} (after-base)={(after - base) * 1024 / N}" ]

/-- Append a refusal notice iff reserving one slot for completion still fits under `cap`. -/
def pushRefusalSys (cap : Nat) (sys : List SysEvent) (s : SysEvent) : List SysEvent :=
  if sys.length + 1 < cap then sys ++ [s] else sys

/-- Decide how `perform` handles one `Effect` for `a`, invoking the matching continuation. -/
def performStep {R : Type} (t : Topology) (cap : Nat) (a : ActorId)
    (mailTo : ActorId → List Envelope) (llmA : Option LlmReq)
    (onDeliver : ActorId → Envelope → R)
    (onSetLlm : LlmReq → R)
    (onRefuse : SysEvent → R) : Effect → R
  | .send to p =>
    if MayTalk t a to ∧ (mailTo to).length < cap then
      onDeliver to ⟨a, p⟩
    else
      onRefuse (.refused to p (if MayTalk t a to then .full else .noChannel))
  | .callLlm p =>
    match llmA with
    | none => onSetLlm p
    | some _ => onRefuse (.llmFailed ⟨.config, none⟩)

/-- Decide which event `runOne` runs next for an actor (cancel > sys > mail > idle). -/
def runOneStep {S R : Type} (step : S → Event → S × List Effect)
    (s : S) (cancelled : Bool) (sysQ : List SysEvent) (mailQ : List Envelope)
    (onCancel : S → List Effect → R)
    (onSys : List SysEvent → S → List Effect → R)
    (onMail : List Envelope → S → List Effect → R)
    (onIdle : R) : R :=
  if cancelled = true then
    let r := step s .cancel
    onCancel r.1 r.2
  else
    match sysQ, mailQ with
    | ev :: rest, _ =>
      let r := step s (.sys ev)
      onSys rest r.1 r.2
    | [], e :: rest =>
      let r := step s (.deliver e)
      onMail rest r.1 r.2
    | [], [] => onIdle

/-! ## Theorems and non-vacuity witnesses -/

theorem defaults_eq :
    defaultActors = 10000 ∧ defaultStewards = 100 ∧ defaultHops = 20 ∧
    mailboxCap = 8 ∧ procStatusPath = "/proc/self/status" := by
  decide

theorem parseActors_nil : parseActors [] = defaultActors := rfl

theorem parseActors_set (s : String) (n : Nat) (h : parseNat s = some n) :
    parseActors [s] = n := by
  simp [parseActors, h]

example : parseActors ["42"] = 42 := parseActors_set _ _ rfl

theorem stub_forwards (s : StubState) (sender h sz : Nat) (hh : h > 0) :
    stub s (.deliver ⟨sender, .ref h sz⟩) =
      ({ s with n := s.n + 1 }, [.send s.next (.ref (h - 1) sz)]) := by
  simp [stub, hh]

example : stub { next := 10, n := 0 } (.deliver ⟨0, .ref 2 1⟩) =
    ({ next := 10, n := 1 }, [.send 10 (.ref 1 1)]) :=
  stub_forwards { next := 10, n := 0 } 0 2 1 (by decide)

theorem stub_stops_at_zero (s : StubState) (sender sz : Nat) :
    stub s (.deliver ⟨sender, .ref 0 sz⟩) = ({ s with n := s.n + 1 }, []) := by
  simp [stub]

theorem topo_roles (K : Nat) :
    (topo K).role 0 = some .principal ∧
    (topo K).role 1 = some .chief ∧
    (topo K).parent 0 = none ∧
    (topo K).parent 1 = some 0 := by
  simp [topo]

theorem nextSibling_wraps (K N a : Nat) (h : ¬ a + K < N) :
    nextSibling K N a = 2 + K + (a - (2 + K)) % K := by
  simp [nextSibling, h]

example : nextSibling 100 1000 950 = 150 := by decide

theorem stubState_default : (default : StubState) = { next := 0, n := 0 } := rfl

theorem initStub_fields (K N a : Nat) :
    initStub K N a = { next := nextSibling K N a, n := 0 } := rfl

theorem initialMail_eq : initialMail = [⟨0, .ref 20 1⟩] := rfl

theorem parseRssKB_none (s : String)
    (h : (s.splitOn "\n").find? (·.startsWith "VmRSS:") = none) :
    parseRssKB s = 0 := by
  simp [parseRssKB, h]

theorem parseRssKB_some (s l : String) (n : Nat)
    (hf : (s.splitOn "\n").find? (·.startsWith "VmRSS:") = some l)
    (hn : ((l.drop 6).trimAscii.copy.takeWhile Char.isDigit).toNat? = some n) :
    parseRssKB s = n := by
  simp [parseRssKB, hf, hn]

example : parseRssKB "" = 0 := by
  apply parseRssKB_none
  have h : "".splitOn "\n" = [""] := by unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [h]

theorem whenHasMail_empty {R : Type} (act idle : R) :
    whenHasMail [] act idle = idle := rfl

theorem whenHasMail_nonempty {R : Type} (e : Envelope) (rest : List Envelope) (act idle : R) :
    whenHasMail (e :: rest) act idle = act := rfl

theorem reportLines_length (N handled base built after : Nat) :
    (reportLines N handled base built after).length = 3 := rfl

theorem pushRefusalSys_fits (cap : Nat) (sys : List SysEvent) (s : SysEvent)
    (h : sys.length + 1 < cap) :
    pushRefusalSys cap sys s = sys ++ [s] := by
  simp [pushRefusalSys, h]

example : pushRefusalSys 8 [] (.llmFailed ⟨.config, none⟩) = [.llmFailed ⟨.config, none⟩] :=
  pushRefusalSys_fits 8 [] _ (by decide)

theorem pushRefusalSys_full (cap : Nat) (sys : List SysEvent) (s : SysEvent)
    (h : ¬ sys.length + 1 < cap) :
    pushRefusalSys cap sys s = sys := by
  simp [pushRefusalSys, h]

theorem performStep_send_ok {R : Type} (t : Topology) (cap : Nat) (a to : ActorId) (p : Payload)
    (mailTo : ActorId → List Envelope) (llmA : Option LlmReq)
    (onDeliver : ActorId → Envelope → R) (onSetLlm : LlmReq → R) (onRefuse : SysEvent → R)
    (ht : MayTalk t a to) (hc : (mailTo to).length < cap) :
    performStep t cap a mailTo llmA onDeliver onSetLlm onRefuse (.send to p) =
      onDeliver to ⟨a, p⟩ := by
  simp [performStep, ht, hc]

example : performStep (topo 100) 8 102 (fun _ => []) none
    (fun to env => (to, env.sender)) (fun _ => (0, 0)) (fun _ => (0, 1))
    (.send 202 (.ref 1 1)) = (202, 102) := by
  decide

theorem runOneStep_cancel {S R : Type} (step : S → Event → S × List Effect)
    (s : S) (sysQ : List SysEvent) (mailQ : List Envelope)
    (onCancel : S → List Effect → R) (onSys : List SysEvent → S → List Effect → R)
    (onMail : List Envelope → S → List Effect → R) (onIdle : R) :
    runOneStep step s true sysQ mailQ onCancel onSys onMail onIdle =
      onCancel (step s .cancel).1 (step s .cancel).2 := by
  simp [runOneStep]

/-! ## Orchestration of `skeleton` (`rssKB` and `main`) -/

/-- Read `/proc/self/status` and extract `VmRSS` in kB. -/
def rssKBM {m : Type → Type} [Functor m] (readFile : String → m String) : m Nat :=
  parseRssKB <$> readFile procStatusPath

/-- Build the initial `N` stub actor states for `K` stewards. -/
def buildStubs (K N : Nat) : Array StubState :=
  Array.ofFn (n := N) fun i => initStub K N i.1

/-- Seed initial mail into crew actors `[2 + K .. N - 1]` using the caller's runtime state update. -/
def seedCrewMail {Rt : Type} (K N : Nat) (setMail : Rt → Nat → List Envelope → Rt) (rt : Rt) : Rt :=
  (List.range' (2 + K) (N - (2 + K))).foldl (fun cur a => setMail cur a initialMail) rt

/-- Run one full pass over crew actors `[2 + K .. N - 1]`, returning `(busy, rt', handled')`. -/
def drainPass {Rt : Type} (K N : Nat)
    (getMail : Rt → Nat → List Envelope)
    (stepActor : Rt → Nat → Rt)
    (rt : Rt) (handled : Nat) : Bool × Rt × Nat :=
  (List.range' (2 + K) (N - (2 + K))).foldl
    (fun (busy, cur, h) a =>
      whenHasMail (getMail cur a)
        (true, stepActor cur a, h + 1)
        (busy, cur, h))
    (false, rt, handled)

/-- Run up to `fuel` passes of `drainPass`, stopping early as soon as a pass handles no messages. -/
def drainLoop {Rt : Type} (K N : Nat)
    (getMail : Rt → Nat → List Envelope)
    (stepActor : Rt → Nat → Rt)
    (fuel : Nat) (rt : Rt) (handled : Nat) : Rt × Nat :=
  match fuel with
  | 0 => (rt, handled)
  | fuel + 1 =>
    let (busy, rt', handled') := drainPass K N getMail stepActor rt handled
    if busy then drainLoop K N getMail stepActor fuel rt' handled' else (rt', handled')

/-- Full `skeleton` orchestration over abstract file-read, line-print, runtime-init, and actor-step ports. -/
def runSkeletonM {m : Type → Type} {Rt : Type} [Monad m]
    (readFile : String → m String)
    (println : String → m Unit)
    (mkRt : Array StubState → Nat → Rt)
    (setMail : Rt → Nat → List Envelope → Rt)
    (getMail : Rt → Nat → List Envelope)
    (stepActor : Rt → Nat → Rt)
    (args : List String) : m Unit := do
  let N := parseActors args
  let K := defaultStewards
  let base ← rssKBM readFile
  let rt0 := mkRt (buildStubs K N) N
  let built ← rssKBM readFile
  let rt1 := seedCrewMail K N setMail rt0
  let (_rt2, handled) := drainLoop K N getMail stepActor (N * (defaultHops + 1) + 1) rt1 0
  let after ← rssKBM readFile
  for line in reportLines N handled base built after do
    println line

theorem rssKBM_eq {m : Type → Type} [Functor m]
    (readFile : String → m String) :
    rssKBM readFile = parseRssKB <$> readFile procStatusPath := rfl

theorem rssKBM_pure (text : String) :
    rssKBM (m := Id) (fun _ => text) = parseRssKB text := rfl

example : rssKBM (m := Id) (fun _ => "") = 0 := by
  rw [rssKBM_pure]
  apply parseRssKB_none
  have h : "".splitOn "\n" = [""] := by unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [h]

theorem buildStubs_size (K N : Nat) : (buildStubs K N).size = N := by
  simp [buildStubs]

theorem buildStubs_zero (K : Nat) : buildStubs K 0 = #[] := by
  simp [buildStubs]

theorem seedCrewMail_empty {Rt : Type} (K N : Nat)
    (setMail : Rt → Nat → List Envelope → Rt) (rt : Rt) (h : N ≤ 2 + K) :
    seedCrewMail K N setMail rt = rt := by
  unfold seedCrewMail
  have h0 : N - (2 + K) = 0 := Nat.sub_eq_zero_of_le h
  simp [h0]

example : seedCrewMail 100 50 (fun _ _ _ => 99) (0 : Nat) = 0 :=
  seedCrewMail_empty 100 50 _ 0 (by decide)

theorem drainPass_empty {Rt : Type} (K N : Nat)
    (getMail : Rt → Nat → List Envelope) (stepActor : Rt → Nat → Rt)
    (rt : Rt) (handled : Nat) (h : N ≤ 2 + K) :
    drainPass K N getMail stepActor rt handled = (false, rt, handled) := by
  unfold drainPass
  have h0 : N - (2 + K) = 0 := Nat.sub_eq_zero_of_le h
  simp [h0]

example : drainPass 100 50 (fun _ _ => initialMail) (fun rt _ => rt) (0 : Nat) 7 = (false, 0, 7) :=
  drainPass_empty 100 50 _ _ 0 7 (by decide)

theorem drainPass_idle {Rt : Type} (K N : Nat) (stepActor : Rt → Nat → Rt)
    (rt : Rt) (handled : Nat) :
    drainPass K N (fun _ _ => []) stepActor rt handled = (false, rt, handled) := by
  unfold drainPass
  have hstep : ∀ (acc : Bool × Rt × Nat) (_a : Nat),
      whenHasMail ([] : List Envelope) (true, stepActor acc.2.1 _a, acc.2.2 + 1) acc = acc := by
    intro acc _a; rfl
  induction List.range' (2 + K) (N - (2 + K)) generalizing rt handled with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih rt handled

theorem drainLoop_zero_fuel {Rt : Type} (K N : Nat)
    (getMail : Rt → Nat → List Envelope) (stepActor : Rt → Nat → Rt)
    (rt : Rt) (handled : Nat) :
    drainLoop K N getMail stepActor 0 rt handled = (rt, handled) := rfl

theorem drainLoop_idle {Rt : Type} (K N : Nat)
    (getMail : Rt → Nat → List Envelope) (stepActor : Rt → Nat → Rt)
    (fuel : Nat) (rt : Rt) (handled : Nat)
    (h : drainPass K N getMail stepActor rt handled = (false, rt, handled)) :
    drainLoop K N getMail stepActor (fuel + 1) rt handled = (rt, handled) := by
  simp [drainLoop, h]

theorem runSkeletonM_zero {m : Type → Type} {Rt : Type} [Monad m] [LawfulMonad m]
    (rss : String) (println : String → m Unit)
    (mkRt : Array StubState → Nat → Rt)
    (setMail : Rt → Nat → List Envelope → Rt)
    (getMail : Rt → Nat → List Envelope)
    (stepActor : Rt → Nat → Rt)
    (args : List String)
    (hN : parseActors args = 0) :
    runSkeletonM (fun _ => pure rss) println mkRt setMail getMail stepActor args =
      (for line in reportLines 0 0 (parseRssKB rss) (parseRssKB rss) (parseRssKB rss) do
        println line) := by
  have hPass : ∀ rt, drainPass defaultStewards 0 getMail stepActor rt 0 = (false, rt, 0) :=
    fun rt => drainPass_empty defaultStewards 0 getMail stepActor rt 0 (by decide)
  have hLoop : ∀ rt, drainLoop defaultStewards 0 getMail stepActor 1 rt 0 = (rt, 0) :=
    fun rt => drainLoop_idle defaultStewards 0 getMail stepActor 0 rt 0 (hPass rt)
  simp [runSkeletonM, rssKBM, hN, hLoop]

example : ((runSkeletonM (m := StateM (List String))
    (fun _ => pure "") (fun l => modify (· ++ [l]))
    (fun _ _ => ()) (fun _ _ _ => ()) (fun _ _ => []) (fun _ _ => ()) ["0"]).run []).2.length = 3 := by
  rw [runSkeletonM_zero (rss := "") (args := ["0"]) _ _ _ _ _
    (parseActors_set "0" 0 rfl)]
  rfl

end LungSpec.SkeletonPlan
