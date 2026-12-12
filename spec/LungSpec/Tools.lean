module

/-! # Tool runtime, first cut (docs/plan.md S4)

A tool call always gets exactly one result, whatever happens: unknown tool, bad arguments, denied by
policy, or a tool that failed. The pipeline is total (`dispatch`), capabilities are a last-match-wins
ruleset with deny as the default (so an unattended agent can do nothing it was not granted), and a
call from a reply cut off by the length limit is never executed.
-/
@[expose] public section

namespace LungSpec

abbrev ToolName := Nat

structure ToolCall where
  id   : Nat
  tool : ToolName
  args : Nat          -- handle of the (out-of-line) argument payload
  deriving DecidableEq

inductive ToolOutcome where
  | ok (size : Nat)
  | unknownTool
  | badArgs
  | denied
  | failed
  | repeated      -- the doom-loop guard: the same call has already been made `limit` times
  deriving DecidableEq

structure ToolResult where
  callId  : Nat
  outcome : ToolOutcome
  deriving DecidableEq

/-- What the registry knows: which tools exist, whether the arguments validate, and whether a tool is read-only (default `false`: state-changing). -/
structure Registry where
  known    : ToolName → Bool
  valid    : ToolName → Nat → Bool
  readOnly : ToolName → Bool := fun _ => false

inductive Verdict | allow | deny
  deriving DecidableEq

/-- Last matching rule wins; no match is a deny. -/
def verdict (rules : List (ToolName → Option Verdict)) (t : ToolName) : Verdict :=
  match rules.reverse.findSome? (fun r => r t) with
  | some v => v
  | none => .deny

/-- The total pipeline. `run` is the actual tool, which may succeed or fail. -/
def dispatch (reg : Registry) (rules : List (ToolName → Option Verdict))
    (run : ToolCall → Option Nat) (c : ToolCall) : ToolResult :=
  if reg.known c.tool = false then ⟨c.id, .unknownTool⟩
  else if reg.valid c.tool c.args = false then ⟨c.id, .badArgs⟩
  else if verdict rules c.tool = .deny then ⟨c.id, .denied⟩
  else match run c with
    | some n => ⟨c.id, .ok n⟩
    | none => ⟨c.id, .failed⟩

/-- A reply cut off by the length limit has unreliable calls: none of them run; each gets `badArgs`. -/
def dispatchAll (reg : Registry) (rules : List (ToolName → Option Verdict))
    (run : ToolCall → Option Nat) (truncated : Bool) (cs : List ToolCall) : List ToolResult :=
  cs.map fun c => if truncated then ⟨c.id, .badArgs⟩ else dispatch reg rules run c

theorem dispatch_id (reg rules run) (c : ToolCall) : (dispatch reg rules run c).callId = c.id := by
  unfold dispatch
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- **Pairing.** Exactly one result per call, in order, for every call. -/
theorem dispatchAll_paired (reg rules run truncated) (cs : List ToolCall) :
    (dispatchAll reg rules run truncated cs).map (·.callId) = cs.map (·.id) := by
  simp only [dispatchAll, List.map_map]
  apply List.map_congr_left
  intro c _
  by_cases h : truncated <;> simp [h, dispatch_id]

/-- A truncated reply executes nothing. -/
theorem truncated_runs_nothing (reg rules run) (cs : List ToolCall) :
    ∀ r ∈ dispatchAll reg rules run true cs, r.outcome = .badArgs := by
  intro r hr
  simp only [dispatchAll, List.mem_map] at hr
  obtain ⟨c, _, rfl⟩ := hr
  simp

/-- Nothing runs unless it exists, validates, and was granted. -/
theorem ok_requires_grant (reg rules run c n) (h : (dispatch reg rules run c).outcome = .ok n) :
    reg.known c.tool = true ∧ reg.valid c.tool c.args = true ∧ verdict rules c.tool = .allow := by
  unfold dispatch at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  rename_i h1 h2 h3
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  cases hv : verdict rules c.tool <;> simp_all

/-- Default deny: with no rules nothing runs. -/
theorem no_rules_no_run (reg run c) : ∀ n, (dispatch reg [] run c).outcome ≠ .ok n := by
  intro n h
  have := (ok_requires_grant reg [] run c n h).2.2
  simp [verdict] at this

/-- Last match wins. -/
theorem verdict_last (rules : List (ToolName → Option Verdict)) (r : ToolName → Option Verdict)
    (t : ToolName) (v : Verdict) (h : r t = some v) : verdict (rules ++ [r]) t = v := by
  simp [verdict, h]

/-! ### Authority attenuation and name collisions -/

/-- A child's effective verdict: it needs the allow of its own rules *and* of its parent's. So a child
can never do what its parent could not (authority attenuates down the tree). -/
def attenuated (parent child : List (ToolName → Option Verdict)) (t : ToolName) : Verdict :=
  if verdict parent t = .allow ∧ verdict child t = .allow then .allow else .deny

theorem attenuated_le_parent (parent child : List (ToolName → Option Verdict)) (t : ToolName)
    (h : attenuated parent child t = .allow) : verdict parent t = .allow := by
  unfold attenuated at h; split at h
  · rename_i hc; exact hc.1
  · cases h

theorem attenuated_le_child (parent child : List (ToolName → Option Verdict)) (t : ToolName)
    (h : attenuated parent child t = .allow) : verdict child t = .allow := by
  unfold attenuated at h; split at h
  · rename_i hc; exact hc.2
  · cases h

/-- Registering a tool whose name is already taken is a hard error (`none`), never a silent shadow. -/
def register (names : List ToolName) (t : ToolName) : Option (List ToolName) :=
  if t ∈ names then none else some (names ++ [t])

theorem register_unique (names : List ToolName) (t : ToolName) (hn : names.Nodup)
    (names' : List ToolName) (h : register names t = some names') : names'.Nodup := by
  unfold register at h
  split at h
  · cases h
  · rename_i hc; cases h
    simp [List.nodup_append, hn]
    intro a ha; exact fun e => hc (e ▸ ha)

theorem register_collision (names : List ToolName) (t : ToolName) (h : t ∈ names) :
    register names t = none := by simp [register, h]

/-! ### Doom-loop guard (progress requirement) -/

/-- How many times this exact call (tool and arguments) was already made. -/
def timesSeen (hist : List (ToolName × Nat)) (c : ToolCall) : Nat :=
  hist.count (c.tool, c.args)

/-- A call repeated `limit` times is refused without running: an agent repeating itself is not
making progress, and the refusal is a result like any other (pairing still holds). -/
def dispatchGuarded (limit : Nat) (hist : List (ToolName × Nat)) (reg : Registry)
    (rules : List (ToolName → Option Verdict)) (run : ToolCall → Option Nat) (c : ToolCall) :
    ToolResult :=
  if limit ≤ timesSeen hist c then ⟨c.id, .repeated⟩ else dispatch reg rules run c

theorem guarded_id (limit hist reg rules run) (c : ToolCall) :
    (dispatchGuarded limit hist reg rules run c).callId = c.id := by
  unfold dispatchGuarded
  split
  · rfl
  · exact dispatch_id _ _ _ _

/-- A call already made `limit` times never runs again. -/
theorem guarded_no_run (limit hist reg rules run) (c : ToolCall) (h : limit ≤ timesSeen hist c) :
    (dispatchGuarded limit hist reg rules run c).outcome = .repeated := by
  simp [dispatchGuarded, h]

/-- The guard only ever removes executions: whatever it lets through, plain dispatch would have run. -/
theorem guarded_ok_sound (limit hist reg rules run) (c : ToolCall) (n : Nat)
    (h : (dispatchGuarded limit hist reg rules run c).outcome = .ok n) :
    (dispatch reg rules run c).outcome = .ok n := by
  unfold dispatchGuarded at h
  split at h
  · simp at h
  · exact h

/-! ### Effect typing: irreversible tools run at most once -/

inductive ToolEffect where
  | reversible | irreversible
  deriving DecidableEq

inductive TLog where
  | intent (id : Nat)   -- written (and synced) BEFORE an irreversible tool is run
  | done (id : Nat)
  deriving DecidableEq

/-- May this call be (re)run, given the tool log? A reversible tool may always run; an irreversible
one only if no intent for it was ever recorded. -/
def mayRun (log : List TLog) (e : ToolEffect) (id : Nat) : Bool :=
  match e with
  | .reversible => true
  | .irreversible => !(decide (TLog.intent id ∈ log))

/-- Starting an irreversible call records the intent first. -/
def begin (log : List TLog) (e : ToolEffect) (id : Nat) : List TLog :=
  match e with
  | .reversible => log
  | .irreversible => log ++ [.intent id]

/-- **At most once.** Once the intent is logged, the call can never run again, whatever the crash. -/
theorem irreversible_once (log : List TLog) (id : Nat) :
    mayRun (begin log .irreversible id) .irreversible id = false := by
  simp [mayRun, begin]

/-- The log only grows (replaying never forgets an intent). -/
theorem intent_persists (log : List TLog) (id : Nat) (e : ToolEffect) (j : Nat)
    (h : TLog.intent j ∈ log) : TLog.intent j ∈ begin log e id := by
  cases e <;> simp [begin, h]

/-- After a crash, an intent with no `done` is of unknown outcome: it is settled as `failed`
(never re-run), so its call still gets its one result. -/
def unresolved (log : List TLog) : List Nat :=
  (log.filterMap fun | .intent i => some i | .done _ => none).filter fun i => !decide (TLog.done i ∈ log)

def settleTools (log : List TLog) : List ToolResult :=
  (unresolved log).map fun i => ⟨i, .failed⟩

theorem settleTools_paired (log : List TLog) :
    (settleTools log).map (·.callId) = unresolved log := by
  simp [settleTools, List.map_map, Function.comp_def]

/-- A settled intent can never run again. -/
theorem unresolved_never_rerun (log : List TLog) (i : Nat) (h : i ∈ unresolved log) :
    mayRun log .irreversible i = false := by
  simp only [unresolved, List.mem_filter, List.mem_filterMap] at h
  obtain ⟨⟨x, hx, hxi⟩, _⟩ := h
  cases x with
  | intent j => simp at hxi; subst hxi; simp [mayRun, hx]
  | done j => simp at hxi

/-! ### Pairing in the transcript -/

/-- A transcript entry about tools: the model asked for a call, or a result was recorded. -/
inductive TEntry where
  | call (id : Nat)
  | result (id : Nat)
  deriving DecidableEq

/-- Every call id in the transcript has a result id after it, and no result lacks a call before it. -/
def Settled : List TEntry → Prop
  | [] => True
  | .call i :: rest => TEntry.result i ∈ rest ∧ Settled rest
  | .result _ :: rest => Settled rest

/-- The entries one assistant turn appends: all its calls, then all its results. -/
def turnEntries (cs : List ToolCall) (rs : List ToolResult) : List TEntry :=
  cs.map (fun c => TEntry.call c.id) ++ rs.map (fun r => TEntry.result r.callId)

theorem settled_of_paired (ids : List Nat) :
    Settled (ids.map TEntry.call ++ ids.map TEntry.result) := by
  suffices ∀ (pre post : List Nat), (∀ i ∈ pre, i ∈ post) →
      Settled (pre.map TEntry.call ++ post.map TEntry.result) from
    this ids ids (fun _ h => h)
  intro pre
  induction pre with
  | nil =>
    intro post _
    induction post with
    | nil => simp [Settled]
    | cons x xs ih => simpa [Settled] using ih (by simp)
  | cons x xs ih =>
    intro post h
    simp only [List.map_cons, List.cons_append, Settled]
    exact ⟨by simp; exact h x (by simp), ih post (fun i hi => h i (by simp [hi]))⟩

/-- **A dispatched turn is settled**: every call the model made has its result recorded. -/
theorem turn_settled (reg rules run truncated) (cs : List ToolCall) :
    Settled (turnEntries cs (dispatchAll reg rules run truncated cs)) := by
  have h := dispatchAll_paired reg rules run truncated cs
  have := settled_of_paired (cs.map (·.id))
  have e : turnEntries cs (dispatchAll reg rules run truncated cs) =
      (cs.map (·.id)).map TEntry.call ++ (cs.map (·.id)).map TEntry.result := by
    have h2 : (dispatchAll reg rules run truncated cs).map (fun r => TEntry.result r.callId) =
        cs.map (fun c => TEntry.result c.id) := by
      have := congrArg (List.map TEntry.result) h
      simpa [List.map_map, Function.comp_def] using this
    simp only [turnEntries, h2, List.map_map, Function.comp_def]
  rw [e]; exact this

/-! ### Non-vacuity witnesses -/

private def wReg : Registry where
  known := fun t => t == 1
  valid := fun t a => t == 1 && a == 42
  readOnly := fun _ => true

private def wAllowRule : ToolName → Option Verdict := fun t => if t == 1 then some .allow else none
private def wDenyRule  : ToolName → Option Verdict := fun t => if t == 1 then some .deny else none
private def wRun       : ToolCall → Option Nat := fun c => if c.tool == 1 then some 99 else none
private def wCall      : ToolCall := ⟨7, 1, 42⟩
private def wCall2     : ToolCall := ⟨8, 1, 42⟩

-- 1. `dispatch_id`
example : (dispatch wReg [wAllowRule] wRun wCall).callId = 7 := by decide

-- 2. `dispatchAll_paired`
example : (dispatchAll wReg [wAllowRule] wRun false [wCall, wCall2]).map (·.callId) = [7, 8] := by
  decide

-- 3. `truncated_runs_nothing`
example : dispatchAll wReg [wAllowRule] wRun true [wCall, wCall2] =
    [⟨7, .badArgs⟩, ⟨8, .badArgs⟩] := by decide

-- 4. `ok_requires_grant`
example : (dispatch wReg [wAllowRule] wRun wCall).outcome = .ok 99 ∧
    wReg.known wCall.tool = true ∧ wReg.valid wCall.tool wCall.args = true ∧
    verdict [wAllowRule] wCall.tool = .allow := by decide

-- 5. `no_rules_no_run`
example : (dispatch wReg [] wRun wCall).outcome = .denied := by decide

-- 6. `verdict_last`
example : wAllowRule 1 = some .allow ∧ verdict [wDenyRule, wAllowRule] 1 = .allow := by decide

-- 7. `attenuated_le_parent` & 8. `attenuated_le_child`
example : attenuated [wAllowRule] [wAllowRule] 1 = .allow ∧
    verdict [wAllowRule] 1 = .allow := by decide

-- 9. `register_unique`
example : ([1, 2] : List ToolName).Nodup ∧ register [1, 2] 3 = some [1, 2, 3] ∧
    ([1, 2, 3] : List ToolName).Nodup := by decide

-- 10. `register_collision`
example : (2 : ToolName) ∈ ([1, 2] : List ToolName) ∧ register [1, 2] 2 = none := by decide

-- 11. `guarded_id`
example : (dispatchGuarded 2 [(1, 42)] wReg [wAllowRule] wRun wCall).callId = 7 := by decide

-- 12. `guarded_no_run`
example : 2 ≤ timesSeen [(1, 42), (1, 42)] wCall ∧
    (dispatchGuarded 2 [(1, 42), (1, 42)] wReg [wAllowRule] wRun wCall).outcome = .repeated := by
  decide

-- 13. `guarded_ok_sound`
example : (dispatchGuarded 2 [(1, 42)] wReg [wAllowRule] wRun wCall).outcome = .ok 99 ∧
    (dispatch wReg [wAllowRule] wRun wCall).outcome = .ok 99 := by decide

-- 14. `irreversible_once`
example : mayRun (begin [] .irreversible 7) .irreversible 7 = false := by decide

-- 15. `intent_persists`
example : TLog.intent 5 ∈ ([TLog.intent 5] : List TLog) ∧
    TLog.intent 5 ∈ begin [TLog.intent 5] .irreversible 7 := by decide

-- 16. `settleTools_paired`
example : (settleTools [TLog.intent 7, TLog.done 7, TLog.intent 8]).map (·.callId) = [8] := by
  decide

-- 17. `unresolved_never_rerun`
example : 8 ∈ unresolved [TLog.intent 7, TLog.done 7, TLog.intent 8] ∧
    mayRun [TLog.intent 7, TLog.done 7, TLog.intent 8] .irreversible 8 = false := by decide

-- 18. `settled_of_paired`
example : Settled (([7, 8] : List Nat).map TEntry.call ++ ([7, 8] : List Nat).map TEntry.result) := by
  simp [Settled]

-- 19. `turn_settled`
example : Settled (turnEntries [wCall, wCall2]
    (dispatchAll wReg [wAllowRule] wRun false [wCall, wCall2])) := by
  simp [turnEntries, dispatchAll, dispatch, wReg, wAllowRule, wRun, wCall, wCall2, verdict, Settled]

end LungSpec

end
