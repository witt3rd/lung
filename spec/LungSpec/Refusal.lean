import LungSpec.Chief
import LungSpec.Steward
/-! # What a refusal says (decision 0007: the wording leaves the handler)

The chief's and the steward's verbs (`LungSpec.Chief.verb`, `LungSpec.Steward.verb`) return a symbolic `Reply`; a refusal is one of
its constructors. The words the model reads for it used to be decided inside the I/O handlers (`Chief.renderRefusal`,
`Fleet.renderRefusal`): about 3,000 expression nodes of trusted, unproved text. They are here, pure and total. A handler now reads
the few facts the wording needs from the world (which members run, the recorded stage, the delivered ref), builds a `ChiefCtx` or
`FleetCtx`, and prints the string.

A wording is a list of segments (`Seg`: a literal, a number, a stage name), rendered by concatenation. That makes two things provable:

* **Always a statement** (`chief_wording_bracketed`, `fleet_wording_bracketed`): every reply, refusal or not, gets a wording that is
  non-empty and bracketed `[...]`, which is how the model tells a tool's refusal from content. A reply that is not a refusal gets the
  one generic error (`chief_wording_generic`), so no constructor falls through without a decision: the match below names every
  non-refusal constructor, so adding a refusal constructor to a `Reply` fails to compile until its wording is written.
* **It names its reason** (`chief_mentions`, `fleet_mentions`): `chiefFacts`/`fleetFacts` lists, for each refusal, what the wording
  must carry: the ask or task it is about, the stage it refused from, the number that bounds it, and a phrase fixed to the kind of
  refusal. Every one of them occurs in the rendered text, as a substring (`∃ a b, text = a ++ fact ++ b`). A refusal has at least
  one fact (`chief_facts_nonempty`, `fleet_facts_nonempty`), so "names its reason" cannot hold vacuously.

What is **not** proved: that the wording is adequate or true (a stage refusal says the stage, not why the ladder forbids it); that two
kinds of refusal never read alike (no injectivity: `refusedStage` and `refusedVerify` both name only the ask and its stage when no report
is missing); that the verb-specific choice among the stage wordings is the right one. Those stay with the golden test
(`impl/Lung/RefusalCheck.lean`), which pins every string byte for byte. -/
namespace LungSpec.Refusal
open LungSpec

/-- The name of a stage in the ledger and in every message. -/
def stageName : Stage → String
  | .spawned => "spawned" | .assigned => "assigned" | .active => "active" | .held => "held"
  | .stalled => "stalled" | .done => "done" | .failed => "failed" | .retired => "retired"

/-- A piece of a wording. -/
inductive Seg
  | lit (s : String)
  | num (n : Nat)
  | stage (st : Stage)
  | call (verb : String) (id : Nat)   -- a verb the message tells the model to call, on a task or ask: "validate_task 3"
  deriving DecidableEq

def Seg.text : Seg → String
  | .lit s => s
  | .num n => toString n
  | .stage st => stageName st
  | .call v id => v ++ " " ++ toString id

/-- The text of a wording. -/
def render : List Seg → String
  | [] => ""
  | s :: t => s.text ++ render t

theorem render_append (a b : List Seg) : render (a ++ b) = render a ++ render b := by
  induction a with
  | nil => simp [render]
  | cons s t ih => simp [render, ih, String.append_assoc]

/-- A segment of a wording occurs in its text. -/
theorem render_mentions {s : Seg} {l : List Seg} (h : s ∈ l) : ∃ a b : String, render l = a ++ s.text ++ b := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    cases h with
    | head => exact ⟨"", render t, by simp [render]⟩
    | tail _ h' =>
      obtain ⟨a, b, e⟩ := ih h'
      exact ⟨x.text ++ a, b, by simp [render, e, String.append_assoc]⟩

/-- The bracket that marks a refusal or error as the tool's own words. -/
def bracket (body : List Seg) : List Seg := [.lit "["] ++ body ++ [.lit "]"]

theorem render_bracket (body : List Seg) : render (bracket body) = "[" ++ render body ++ "]" := by
  simp [bracket, render_append, render, Seg.text, String.append_assoc]

theorem bracket_mem {s : Seg} {body : List Seg} (h : s ∈ body) : s ∈ bracket body := by
  simp [bracket, h]

/-- The wording of a reply that is not a refusal where a refusal was expected, and of any reply the handler cannot place. -/
def generic : List Seg := [.lit "tool error: unexpected reply"]

/-! ## Phrases fixed to a kind of refusal (a fact the wording must carry, and the words it is written with) -/
def phTaken := "is already in the record"
def phCap := "the cap"
def phLedger := "in the ledger"
def phRunning := "is still running"
def phRestarted := "already restarted"
def phSteer := "only a running steward can be steered"
def phMessage := "needs a `message`"
def phQuestion := "a decision needs a question"
def phLanded := "has not landed on main"
def phNotIn := "is not in the record"
def phNoTask := "no task"
def phCrewSteer := "only a running crew member can be steered"
def phAuthority := "the principal's explicit authority"
def phBrief := "the brief is incomplete"
def phCrewDone := "its crew has not finished"
def phNoCall := "No crew was started and no model call was made."
def phToDo := "What to do:"
def phJailRO := "read-only in the crew's jail"
def phProtected := "the protected set"
def phBaseRed := "is red on the base"

/-- No phrase is empty (a fact that is the empty string would be mentioned by every text). -/
theorem phrases_nonempty :
    [phTaken, phCap, phLedger, phRunning, phRestarted, phSteer, phMessage, phQuestion, phLanded, phNotIn, phNoTask, phCrewSteer,
     phAuthority, phBrief, phCrewDone, phNoCall, phToDo, phJailRO, phProtected, phBaseRed].all (fun p => decide (p ≠ "")) = true := by
  decide

/-! ## The chief -/
section Chief
open LungSpec.Chief (Reply)

/-- What the handler reads from the world for a chief wording. -/
structure ChiefCtx where
  verb     : String            -- the verb the model called
  issue    : Option Nat := none -- the ask the call named, when it named one
  maxItems : Nat               -- the record's cap
  running  : Nat → Bool        -- is a steward running for this ask
  refOf    : Nat → String      -- the ref delivered for this ask ("" when none)

/-- A reply that is not a refusal: the verb succeeded, or listed, or showed. -/
def chiefIsOk : Reply → Bool
  | .taken _ | .started _ _ | .steerQueued _ | .validating _ | .held _ _ | .closed _ | .listed | .shown _ => true
  | .alreadyTaken _ | .refusedCap | .noSuchAsk _ | .refusedIncomplete _ | .notInRecord _ | .refusedRunning _ | .refusedStage _ _
  | .refusedRestarts _ _ | .refusedNotRunning _ _ | .needsMessage | .refusedVerify _ _ _ | .needsQuestion | .refusedNotLanded _ => false

def chiefBody (c : ChiefCtx) : Reply → List Seg
  | .alreadyTaken n => [.lit "#", .num n, .lit " ", .lit phTaken]
  | .refusedCap => [.lit "refused: the record already holds ", .num c.maxItems, .lit " items (", .lit phCap, .lit ")"]
  | .noSuchAsk n => [.lit "no open ask #", .num n, .lit " ", .lit phLedger]
  | .refusedIncomplete intentMissing =>
    let field : String := if intentMissing then "Intent" else "Done when"
    (match c.issue with
      | some n => [.lit "refused: ask #", .num n, .lit " has no "]
      | none => [.lit "refused: ask has no "]) ++
      [.lit field, .lit ". I will not guess it: ask the principal to complete the ask."]
  | .notInRecord n =>
    if c.verb == "start_steward" then [.lit "#", .num n, .lit " ", .lit phNotIn, .lit "; take_ask ", .num n, .lit " first"]
    else [.lit "#", .num n, .lit " ", .lit phNotIn]
  | .refusedRunning n => [.lit "refused: the steward for #", .num n, .lit " ", .lit phRunning, .lit "; steer it with steer_steward, or wait for its report"]
  | .refusedStage n st =>
    if c.verb == "close_ask" then
      [.lit "refused: closing the ask is not a legal transition from '", .stage st, .lit "' (only an ask a validator has passed can be closed)"]
    else if c.verb == "ask_principal" then
      [.lit "refused: holding the ask for the principal is not a legal transition from '", .stage st, .lit "'"]
    else [.lit "refused: #", .num n, .lit " is '", .stage st, .lit "'"]
  | .refusedRestarts n k => [.lit "refused: the steward for #", .num n, .lit " was ", .lit phRestarted, .lit " ", .num k, .lit " times; ask_principal instead"]
  | .refusedNotRunning n st =>
    [.lit "refused: #", .num n, .lit " is '", .stage st, .lit "'"] ++ (if c.running n then [] else [.lit " and its steward is not running"]) ++
      [.lit "; ", .lit phSteer]
  | .needsMessage => [.lit "tool error: steer_steward ", .lit phMessage]
  | .refusedVerify n st reportMissing =>
    [.lit "refused: #", .num n, .lit " is '", .stage st, .lit "'"] ++ (if reportMissing then [.lit " and its steward has not reported"] else [])
  | .needsQuestion => [.lit "refused: ", .lit phQuestion, .lit "; it must stand alone and lead with the evidence"]
  | .refusedNotLanded n =>
    [.lit "refused: the work on ", .lit (c.refOf n), .lit " ", .lit phLanded,
     .lit ", and retiring an ask needs proof that it landed. It is verified and done; the principal's authority is needed to merge it: use ask_principal (merge authority), and close_ask once it has landed."]
  | .taken _ | .started _ _ | .steerQueued _ | .validating _ | .held _ _ | .closed _ | .listed | .shown _ => generic

/-- The facts a chief refusal's wording must carry: what it is about, where it stands, and the kind of refusal. -/
def chiefFacts (c : ChiefCtx) : Reply → List Seg
  | .alreadyTaken n => [.num n, .lit phTaken]
  | .refusedCap => [.num c.maxItems, .lit phCap]
  | .noSuchAsk n => [.num n, .lit phLedger]
  | .refusedIncomplete intentMissing => [.lit (if intentMissing then "Intent" else "Done when")]
  | .notInRecord n => [.num n, .lit phNotIn]
  | .refusedRunning n => [.num n, .lit phRunning]
  | .refusedStage _ st => [.stage st]
  | .refusedRestarts n k => [.num n, .num k, .lit phRestarted]
  | .refusedNotRunning n st => [.num n, .stage st, .lit phSteer]
  | .needsMessage => [.lit phMessage]
  | .refusedVerify n st _ => [.num n, .stage st]
  | .needsQuestion => [.lit phQuestion]
  | .refusedNotLanded n => [.lit (c.refOf n), .lit phLanded]
  | .taken _ | .started _ _ | .steerQueued _ | .validating _ | .held _ _ | .closed _ | .listed | .shown _ => []

/-- The words for a chief reply that refused. -/
def chiefWording (c : ChiefCtx) (r : Reply) : String := render (bracket (chiefBody c r))

theorem chief_wording_bracketed (c : ChiefCtx) (r : Reply) :
    ∃ body : String, chiefWording c r = "[" ++ body ++ "]" := ⟨render (chiefBody c r), render_bracket _⟩

theorem chief_wording_nonempty (c : ChiefCtx) (r : Reply) : 2 ≤ (chiefWording c r).length := by
  simp [chiefWording, render_bracket, String.length_append]
  have h1 : "[".length = 1 := by decide
  have h2 : "]".length = 1 := by decide
  omega

theorem chief_wording_generic (c : ChiefCtx) (r : Reply) (h : chiefIsOk r = true) : chiefWording c r = "[tool error: unexpected reply]" := by
  cases r <;> simp [chiefIsOk] at h <;> simp [chiefWording, chiefBody, generic, render_bracket, render, Seg.text]

theorem chief_facts_nonempty (c : ChiefCtx) (r : Reply) (h : chiefIsOk r = false) : chiefFacts c r ≠ [] := by
  cases r <;> simp [chiefIsOk] at h <;> simp [chiefFacts]

theorem chief_facts_none (c : ChiefCtx) (r : Reply) (h : chiefIsOk r = true) : chiefFacts c r = [] := by
  cases r <;> simp [chiefIsOk] at h <;> simp [chiefFacts]

theorem chief_facts_in_body (c : ChiefCtx) (r : Reply) : ∀ f ∈ chiefFacts c r, f ∈ chiefBody c r := by
  cases r <;> simp [chiefFacts, chiefBody] <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try simp)

/-- Every fact a chief refusal names occurs in the text the model reads. -/
theorem chief_mentions (c : ChiefCtx) (r : Reply) : ∀ f ∈ chiefFacts c r, ∃ a b : String, chiefWording c r = a ++ f.text ++ b :=
  fun f hf => render_mentions (bracket_mem (chief_facts_in_body c r f hf)) |>.imp fun a h => h.imp fun b h' => by
    simpa [chiefWording] using h'

end Chief

/-! ## The steward -/
section Fleet
open LungSpec.Steward (Reply)
open LungSpec.Feasibility (Blocked)

/-- What the handler reads from the world for a steward wording. -/
structure FleetCtx where
  verb     : String
  project  : Nat
  request  : Nat
  maxTasks : Nat
  stageOf  : Nat → Option Stage  -- the recorded stage of a task, none when the record has no such task
  crewRuns : Nat → Bool          -- is a crew member running for this task

def fleetIsOk : Reply → Bool
  | .assigned _ _ _ | .validating _ _ _ | .reworking _ | .steerQueued _ | .landing _ | .delivering _ | .stopped _ | .listed | .shown _ => true
  | .refusedCap | .refusedBrief | .refusedInfeasible _ | .noSuchTask _ | .refusedStage _ _ | .refusedNotFinished _ | .refusedNotRunning _ | .refusedAuthority _ | .refusedDelivered _ => false

/-- Why each kind of blocked path cannot be written, in plain words (the kinds present, in a fixed order). -/
def explainOf (bs : List Blocked) : String :=
  "; ".intercalate ([Feasibility.PathKind.readOnly, .protectedSet, .badPath].filterMap fun k =>
    if (Feasibility.group bs k).isEmpty then none
    else some (match k with
      | .readOnly => phJailRO ++ " (scripts/, spec/, substrate/, CODEOWNERS, AGENTS.md, .config/ and .github/ by default)"
      | .protectedSet => "in " ++ phProtected ++ " (scripts/protected-paths.txt), which lands as its own commit through scripts/land-direct, never as a crew's task"
      | .badPath => "not a path inside the repository: name each file relative to the repository root, no leading `/`, no `..` out of it, not empty"))

def fleetBody (c : FleetCtx) : Reply → List Seg
  | .noSuchTask id => [.lit phNoTask, .lit " ", .num id]
  | .refusedStage id st =>
    if c.verb == "validate_task" then [.lit "refused: task ", .num id, .lit " is '", .stage st, .lit "'; only a finished, active task can be validated"]
    else if c.verb == "rework_task" then [.lit "refused: task ", .num id, .lit " is '", .stage st, .lit "'; only an active task can be reworked"]
    else if c.verb == "land_task" then [.lit "refused: task ", .num id, .lit " is '", .stage st, .lit "'; only a task a validator has passed (done) can land"]
    else if c.verb == "deliver_task" then [.lit "refused: task ", .num id, .lit " is '", .stage st, .lit "'; only a task a validator has passed (done) can be delivered"]
    else [.lit "task ", .num id, .lit " is '", .stage st, .lit "'; the task cannot be stopped from there"]
  | .refusedDelivered id => [.lit "refused: task ", .num id, .lit " has already been delivered (or its delivery is running); a task is delivered once"]
  | .refusedNotFinished id =>
    [.lit "refused: task ", .num id, .lit " is '", .stage .active, .lit "' and ", .lit phCrewDone, .lit "; only a finished, active task can be validated"]
  | .refusedNotRunning id =>
    [.lit "refused: task ", .num id, .lit " is '", (match c.stageOf id with | some st => .stage st | none => .lit "?"), .lit "'"] ++
      (if c.crewRuns id then [] else [.lit " and its crew is not running"]) ++ [.lit "; ", .lit phCrewSteer]
  | .refusedAuthority _ =>
    [.lit "refused: merging needs ", .lit phAuthority, .lit " for project ", .num c.project, .lit ", request ", .num c.request,
     .lit ", and none is on file. Ask the principal to run: lung-agent grant ", .num c.project, .lit " ", .num c.request, .lit " merge"]
  | .refusedCap => [.lit "refused: this steward already holds ", .num c.maxTasks, .lit " tasks (", .lit phCap, .lit "); settle some first"]
  | .refusedBrief =>
    [.lit "refused: ", .lit phBrief, .lit ". A brief needs goal, done_when (what counts as complete), delivery (branch|pr|none) and autonomy (read_only|edit|edit_and_commit); I will not guess a missing field."]
  | .refusedInfeasible (.paths bs) =>
    [.lit "blocked(", .lit (Feasibility.tagOf bs), .lit "): the crew cannot do this task: every path it names is one a crew cannot write (", .lit (explainOf bs), .lit "). ",
     .lit phNoCall, .lit " ", .lit phToDo, .lit " name the files the crew can write; split the task so each part names its own; or declare it read_only if it changes nothing."]
  | .refusedInfeasible (.baseRed c) =>
    [.lit "blocked(redBase: ", .lit c, .lit "): the finish gate ", .lit phBaseRed, .lit ", and a crew may not finish before the gate passes, so it could never finish. ", .lit phNoCall,
     .lit " ", .lit phToDo, .lit " fix the base first (a fix(ci) change), then delegate again; or declare the task read_only if it changes nothing."]
  | .assigned _ _ _ | .validating _ _ _ | .reworking _ | .steerQueued _ | .landing _ | .delivering _ | .stopped _ | .listed | .shown _ => generic

def fleetFacts (c : FleetCtx) : Reply → List Seg
  | .noSuchTask id => [.lit phNoTask, .num id]
  | .refusedStage id st => [.num id, .stage st]
  | .refusedNotFinished id => [.num id, .stage .active, .lit phCrewDone]
  | .refusedDelivered id => [.num id]
  | .refusedNotRunning id => [.num id, .lit phCrewSteer]
  | .refusedAuthority _ => [.lit phAuthority, .num c.project, .num c.request]
  | .refusedCap => [.num c.maxTasks, .lit phCap]
  | .refusedBrief => [.lit phBrief]
  | .refusedInfeasible (.paths bs) => [.lit (Feasibility.tagOf bs), .lit phNoCall, .lit phToDo]
  | .refusedInfeasible (.baseRed c) => [.lit c, .lit phBaseRed, .lit phNoCall, .lit phToDo]
  | .assigned _ _ _ | .validating _ _ _ | .reworking _ | .steerQueued _ | .landing _ | .delivering _ | .stopped _ | .listed | .shown _ => []

def fleetWording (c : FleetCtx) (r : Reply) : String := render (bracket (fleetBody c r))

theorem fleet_wording_bracketed (c : FleetCtx) (r : Reply) :
    ∃ body : String, fleetWording c r = "[" ++ body ++ "]" := ⟨render (fleetBody c r), render_bracket _⟩

theorem fleet_wording_nonempty (c : FleetCtx) (r : Reply) : 2 ≤ (fleetWording c r).length := by
  simp [fleetWording, render_bracket, String.length_append]
  have h1 : "[".length = 1 := by decide
  have h2 : "]".length = 1 := by decide
  omega

theorem fleet_wording_generic (c : FleetCtx) (r : Reply) (h : fleetIsOk r = true) : fleetWording c r = "[tool error: unexpected reply]" := by
  cases r <;> simp [fleetIsOk] at h <;> simp [fleetWording, fleetBody, generic, render_bracket, render, Seg.text]

theorem fleet_facts_nonempty (c : FleetCtx) (r : Reply) (h : fleetIsOk r = false) : fleetFacts c r ≠ [] := by
  cases r with
  | refusedInfeasible w => cases w <;> simp [fleetFacts]
  | _ => simp [fleetIsOk] at h <;> simp [fleetFacts]

theorem fleet_facts_none (c : FleetCtx) (r : Reply) (h : fleetIsOk r = true) : fleetFacts c r = [] := by
  cases r <;> simp [fleetIsOk] at h <;> simp [fleetFacts]

theorem fleet_facts_in_body (c : FleetCtx) (r : Reply) : ∀ f ∈ fleetFacts c r, f ∈ fleetBody c r := by
  cases r with
  | refusedInfeasible w => cases w <;> simp [fleetFacts, fleetBody]
  | _ => simp [fleetFacts, fleetBody] <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try simp)

/-- Every fact a steward refusal names occurs in the text the model reads. -/
theorem fleet_mentions (c : FleetCtx) (r : Reply) : ∀ f ∈ fleetFacts c r, ∃ a b : String, fleetWording c r = a ++ f.text ++ b :=
  fun f hf => render_mentions (bracket_mem (fleet_facts_in_body c r f hf)) |>.imp fun a h => h.imp fun b h' => by
    simpa [fleetWording] using h'

end Fleet

/-! ### The first-write stop: the report of a run that was ended at its first write to a read-only path -/

/-- What a crew is told, and what its report says, when its run is ended at its first write to a path the jail mounts read-only: the typed `blocked(readOnlyPath ...)` (the harness-authored
outcome of the typed-outcome design), in plain words, and what to do. -/
def writeStopBody (bs : List Feasibility.Blocked) : List Seg :=
  [.lit "blocked(", .lit (Feasibility.tagOf bs), .lit "): this run wrote to a path that is ", .lit phJailRO, .lit ", so it was stopped at its first write there and no further model call was made. ",
   .lit phToDo, .lit " give the change to a lane that can write there; name only files the crew can write; or declare the task read_only if it changes nothing."]

def writeStopWording (bs : List Feasibility.Blocked) : String := render (bracket (writeStopBody bs))

theorem writeStop_bracketed (bs : List Feasibility.Blocked) : ∃ body : String, writeStopWording bs = "[" ++ body ++ "]" := ⟨render (writeStopBody bs), render_bracket _⟩

/-- **The report of a run's first write to a read-only path**, from the jail's read-only entries (absolute), the work tree and the STRUCTURED parts of a tool result (`Feasibility.writeBlock`: the uncaught
exception, the outputs of a failed command): none when they name no refused write under them. -/
def writeStop (ro : List String) (work : String) (error : Option String) (outs : List String) : Option String :=
  match Feasibility.writeBlock ro work error outs with
  | [] => none
  | bs => some (writeStopWording bs)

/-- **A stop only for a refused read-only write**: a report exists only when the result names such a path (`Feasibility.writeBlock` is non-empty), and it carries them. -/
theorem writeStop_some (ro : List String) (work : String) (error : Option String) (outs : List String) (m : String) (h : writeStop ro work error outs = some m) :
    ∃ bs, Feasibility.writeBlock ro work error outs = bs ∧ bs ≠ [] ∧ m = writeStopWording bs := by
  unfold writeStop at h
  cases hb : Feasibility.writeBlock ro work error outs with
  | nil => simp [hb] at h
  | cons x xs => simp [hb] at h; exact ⟨x :: xs, rfl, by simp, h.symm⟩

/-- **The stop names every path it stopped on, in the typed tag.** -/
theorem writeStop_mentions (bs : List Feasibility.Blocked) : ∃ a b : String, writeStopWording bs = a ++ Feasibility.tagOf bs ++ b := by
  have hm : Seg.lit (Feasibility.tagOf bs) ∈ bracket (writeStopBody bs) := bracket_mem (by simp [writeStopBody])
  obtain ⟨a, b, e⟩ := render_mentions hm
  exact ⟨a, b, by simpa [writeStopWording, Seg.text] using e⟩


/-- Where a run that ended with a blocked stop keeps its report: beside its journal. `lung-agent --recover` finds it there and refuses to resume (the stop ended the run in the handler with a model call pending, so a resumed run would ask the model again). -/
def blockedMarker (journal : String) : String := journal ++ ".blocked"

/-- What `--recover` says instead of resuming a run that ended with a blocked stop: bracketed, naming the journal and carrying the stop's own report. -/
def recoverRefusedBody (journal report : String) : List Seg :=
  [.lit "refused: the run in ", .lit journal, .lit " ended with a blocked stop and is not resumed (a resumed run would ask the model again). Its report: ", .lit report,
   .lit " ", .lit phToDo, .lit " fix what blocked it (or give the change to a lane that can), then start a new task."]

def recoverRefused (journal report : String) : String := render (bracket (recoverRefusedBody journal report))

theorem recoverRefused_bracketed (j r : String) : ∃ body : String, recoverRefused j r = "[" ++ body ++ "]" := ⟨render (recoverRefusedBody j r), render_bracket _⟩

/-- **The refusal names the journal and carries the stop's report.** -/
theorem recoverRefused_mentions (j r : String) : (∃ a b : String, recoverRefused j r = a ++ j ++ b) ∧ ∃ a b : String, recoverRefused j r = a ++ r ++ b := by
  have h1 : Seg.lit j ∈ bracket (recoverRefusedBody j r) := bracket_mem (by simp [recoverRefusedBody])
  have h2 : Seg.lit r ∈ bracket (recoverRefusedBody j r) := bracket_mem (by simp [recoverRefusedBody])
  obtain ⟨a, b, e⟩ := render_mentions h1
  obtain ⟨a', b', e'⟩ := render_mentions h2
  exact ⟨⟨a, b, by simpa [recoverRefused, Seg.text] using e⟩, ⟨a', b', by simpa [recoverRefused, Seg.text] using e'⟩⟩

/-! ## Words the handlers still wrote inline, for a call that is not a reply of a verb -/

/-- A verb called without an argument it needs. -/
def needsArg (verb arg : String) : String := "[tool error: " ++ verb ++ " needs `" ++ arg ++ "`]"
/-- The doom-loop guard's refusal (the same read-only call a third time). -/
def repeatRefused : String := "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"
/-- Arguments that are not JSON. -/
def badArgs : String := "[tool error: the arguments are not valid JSON]"
/-- A verb name the handler does not have. -/
def unknownVerb (name : String) : String := "[tool error: unknown verb " ++ name ++ "]"

/-- These carry what they are about: the verb and the argument it lacks, the verb name that is unknown. -/
theorem needsArg_names (verb arg : String) : needsArg verb arg = "[tool error: " ++ verb ++ " needs `" ++ arg ++ "`]" := by
  rfl

theorem unknownVerb_names (name : String) : unknownVerb name = "[tool error: unknown verb " ++ name ++ "]" := by
  rfl

end LungSpec.Refusal
