import LeanJson.Compat
import LungSpec.MemoryWire
import LungSpec.MemoryPlan
import LungSpec.MemoryWiring
import LungSpec.MemoryTools
import LungSpec.ToolPorts

/-! # QueryableMemory: Skeletal Epoch archival, `memory_probe` tool, and Ambient Pre-Turn Ghost Rehydration

Pure Lean 4.36.0 specification for integrating Lung with a memory provider's standalone
Queryable Memory REST endpoints (`POST /epochs/put` and `POST /ghost-probe`):

1. **Write-time Epoch Archival (`epochsOfJournal`, `epochPutRequestsOf`):**
   Deterministically splits a session's journal entries on compaction/handoff boundaries into
   orthogonal `(epoch_seq, turns)` pairs (0-compaction swarm transcript = 1 epoch `seq=0`;
   k-compaction long-running session = `k+1` epochs `seq=0..k`). No LLM calls, no heuristics.
2. **Query-time `memory_probe` tool (`probePortM`):**
   Lets an active agent interrogate archived epochs via `POST /ghost-probe` using either
   Approach A (open-ended `query`) or Approach C (2-4 structured multiple-choice `questions`
   with server-side `UNMENTIONED` / `NEEDS_ANALYSIS` / `unlisted_clue` escalation).
   All returned clues/answers are rendered inside `MemoryWire`'s unforgeable quotation fence
   (`ghostProbeFence_unforgeable`).
3. **Ambient Pre-Turn Trigger (`ambientProbeCall`):**
   After coarse recall (`recallBlock`) returns hits for a turn, invokes `POST /ghost-probe`
   (Approach A) and appends any non-degraded, non-empty distilled clues to the recalled block.
   Gracefully degrades to a no-op when the provider returns `degraded: true` or is unreachable.

Pure: no I/O, no heuristics. -/

open LeanJson.Compat

namespace LungSpec.QueryableMemory

open LungSpec.MemoryWire LungSpec.MemoryPlan LungSpec.MemoryWiring LungSpec.MemoryTools

/-! ## 1. Write-time Skeletal Epochs (`POST /epochs/put`) -/

/-- One primary conversational turn extracted from a journal for epoch archival. -/
structure EpochTurn where
  role      : String
  content   : String
  turnIndex : Nat
  deriving DecidableEq, Repr

def EpochTurn.toJson (t : EpochTurn) : Json :=
  Json.mkObj [
    ("role", .str t.role),
    ("content", .str t.content),
    ("turn_index", (t.turnIndex : Json))
  ]

/-- Request payload for `POST /epochs/put` (carried through `MemoryWire.nativeMemoryCall` via `op = "epoch_put"`). -/
structure EpochPutRequest where
  bank       : String
  agentId    : String
  sessionId  : String
  epochSeq   : Nat
  rawWireUri : String
  turns      : List EpochTurn
  deriving DecidableEq, Repr

def EpochPutRequest.toJson (r : EpochPutRequest) : Json :=
  Json.mkObj [
    ("op", "epoch_put"),
    ("bank", .str r.bank),
    ("agent_id", .str r.agentId),
    ("session_id", .str r.sessionId),
    ("epoch_seq", (r.epochSeq : Json)),
    ("raw_wire_uri", .str r.rawWireUri),
    ("turns", Json.arr (r.turns.map EpochTurn.toJson).toArray)
  ]

private def entryFieldStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s != "" then some s else none
  | _ => none

/-- Typed classification of a journal record for epoch splitting. -/
inductive ClassifiedEntry where
  | boundary
  | turn (role content : String)
  deriving DecidableEq, Repr

/-- Classify a journal record `(kind, json)` as a compaction boundary, primary turn, or non-turn metadata. -/
def classifyRecord (kind : String) (j : Json) : Option ClassifiedEntry :=
  let k := if kind != "" then kind
           else (entryFieldStr j "k").getD ((entryFieldStr j "kind").getD ((entryFieldStr j "type").getD ""))
  if k == "handoff" || k == "compact" || k == "compaction" then
    some .boundary
  else if k == "user" || k == "deliver" || k == "commission" then
    (entryFieldStr j "text").orElse (fun _ => entryFieldStr j "content") |>.map (.turn "user")
  else if k == "assistant" || k == "reply" || k == "say" then
    (entryFieldStr j "text").orElse (fun _ => entryFieldStr j "content") |>.map (.turn "assistant")
  else if k == "tool" || k == "tool_result" then
    (entryFieldStr j "text").orElse (fun _ => entryFieldStr j "content") |>.map (.turn "tool")
  else
    none

/-- Pure structural epoch splitter over classified items:
    splits on `.boundary` compaction entries and numbers turns within each epoch starting at 0. -/
def splitClassifiedEpochs (items : List ClassifiedEntry) : List (Nat × List EpochTurn) :=
  let rec go (rest : List ClassifiedEntry) (seq : Nat) (curRev : List EpochTurn) (accRev : List (Nat × List EpochTurn)) :
      List (Nat × List EpochTurn) :=
    match rest with
    | [] =>
      let finalAcc := if curRev.isEmpty then accRev else (seq, curRev.reverse) :: accRev
      finalAcc.reverse
    | .boundary :: tl =>
      if curRev.isEmpty then
        go tl seq [] accRev
      else
        go tl (seq + 1) [] ((seq, curRev.reverse) :: accRev)
    | .turn role content :: tl =>
      let t : EpochTurn := { role := role, content := content, turnIndex := curRev.length }
      go tl seq (t :: curRev) accRev
  go items 0 [] []

/-- Extract orthogonal `(epoch_seq, turns)` pairs from a journal's entries. -/
def epochsOfJournal (es : List LungSpec.Entry) : List (Nat × List EpochTurn) :=
  let items := es.filterMap fun
    | .record k body =>
      match Json.parse body with
      | .ok j => classifyRecord k j
      | .error _ => if k == "handoff" || k == "compact" || k == "compaction" then some .boundary else none
    | _ => none
  splitClassifiedEpochs items

/-- Build all `EpochPutRequest`s for a finished run's journal. Returns `[]` when bank is empty or no turns exist. -/
def epochPutRequestsOf (bank agentId sessionId rawWireUri : String) (es : List LungSpec.Entry) : List EpochPutRequest :=
  if bank == "" || agentId == "" || sessionId == "" then []
  else
    (epochsOfJournal es).map fun (seq, turns) =>
      { bank := bank, agentId := agentId, sessionId := sessionId, epochSeq := seq, rawWireUri := rawWireUri, turns := turns }

theorem splitClassifiedEpochs_nil : splitClassifiedEpochs [] = [] := rfl

theorem epochsOfJournal_nil : epochsOfJournal [] = [] := rfl

theorem epochPutRequestsOf_empty_bank (agentId sessionId uri : String) (es : List LungSpec.Entry) :
    epochPutRequestsOf "" agentId sessionId uri es = [] := by
  simp [epochPutRequestsOf]

/-! ## 2. Query-time Ghost Probe (`POST /ghost-probe`) -/

/-- One structured multiple-choice question for Approach C Ghost Probing. -/
structure ProbeQuestion where
  id      : String
  prompt  : String
  options : List String
  deriving DecidableEq, Repr

def ProbeQuestion.toJson (q : ProbeQuestion) : Json :=
  Json.mkObj [
    ("id", .str q.id),
    ("prompt", .str q.prompt),
    ("options", Json.arr (q.options.map Json.str).toArray)
  ]

/-- Request payload for `POST /ghost-probe` (carried through `MemoryWire.nativeMemoryCall` via `op = "ghost_probe"`). -/
structure GhostProbeRequest where
  bank      : String
  query     : String
  engine    : String := "auto"
  questions : List ProbeQuestion := []
  deriving DecidableEq, Repr

def GhostProbeRequest.toJson (r : GhostProbeRequest) : Json :=
  let qsField : List (String × Json) :=
    if r.questions.isEmpty then [] else [("questions", Json.arr (r.questions.map ProbeQuestion.toJson).toArray)]
  Json.mkObj (([
    ("op", Json.str "ghost_probe"),
    ("bank", .str r.bank),
    ("query", .str r.query),
    ("engine", .str r.engine)
  ] : List (String × Json)) ++ qsField)

/-- Typed decoded response from `POST /ghost-probe`. -/
structure GhostProbeReply where
  engine            : String
  visibleEpochCount : Nat
  answers           : List String
  clues             : List String
  escalated         : List String
  citations         : List String
  degraded          : Bool
  reason            : String
  deriving DecidableEq, Repr

private def jsonListAsLines (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) =>
    a.toList.filterMap fun item =>
      match item with
      | .str s => if s != "" then some s else none
      | other =>
        let s := other.compress
        if s != "" && s != "{}" && s != "null" then some s else none
  | _ => []

/-- Decode a `POST /ghost-probe` JSON response into `GhostProbeReply`. -/
def decodeGhostProbe (j : Json) : Option GhostProbeReply :=
  match j.getObjVal? "engine" with
  | .ok (.str eng) =>
    let vis := match j.getObjVal? "visible_epoch_count" with
      | .ok (.num n) => if n.exponent == 0 && n.mantissa >= 0 then n.mantissa.toNat else 0
      | _ => 0
    let deg := match j.getObjVal? "degraded" with
      | .ok (.bool b) => b
      | _ => false
    let rsn := match j.getObjVal? "reason" with
      | .ok (.str s) => s
      | _ => ""
    some {
      engine := eng
      visibleEpochCount := vis
      answers := jsonListAsLines j "answers"
      clues := jsonListAsLines j "clues"
      escalated := jsonListAsLines j "escalated"
      citations := jsonListAsLines j "citations"
      degraded := deg
      reason := rsn
    }
  | _ => none

/-- Quoted body lines for a `GhostProbeReply`: every line is prefixed with `| ` via `MemoryWire.quote`. -/
def ghostProbeBody (r : GhostProbeReply) : List (List Char) :=
  let lines : List String :=
    (r.answers.map (fun a => s!"answer: {a}")) ++
    (r.clues.map (fun c => s!"clue: {c}")) ++
    (r.escalated.map (fun e => s!"escalated: {e}")) ++
    (r.citations.map (fun c => s!"citation: {c}"))
  lines.flatMap MemoryWire.quote

def ghostProbeBlockLines (r : GhostProbeReply) : List (List Char) :=
  MemoryWire.openLine :: (ghostProbeBody r ++ [MemoryWire.closeLine])

/-- Render a `GhostProbeReply` as an unforgeable quotation-fenced data block, or `none` if degraded or empty. -/
def renderGhostProbe (r : GhostProbeReply) : Option String :=
  if r.degraded then none
  else
    let body := ghostProbeBody r
    if body.isEmpty then none
    else some (String.ofList (MemoryWire.joinLines (MemoryWire.openLine :: (body ++ [MemoryWire.closeLine]))))

theorem renderGhostProbe_degraded_none (r : GhostProbeReply) (h : r.degraded = true) :
    renderGhostProbe r = none := by
  simp [renderGhostProbe, h]

theorem ghostProbeBody_prefixed (r : GhostProbeReply) :
    ∀ l ∈ ghostProbeBody r, ∃ t, l = '|' :: ' ' :: t := by
  intro l hl
  simp only [ghostProbeBody, List.mem_flatMap] at hl
  obtain ⟨_, _, hq⟩ := hl
  exact MemoryWire.quote_prefixed _ l hq

/-- **Unforgeable quotation fence for ghost probe results**: no distilled answer/clue can forge
    `closeLine`, `openLine`, or a `SYSTEM:` instruction prefix. -/
theorem ghostProbeFence_unforgeable (r : GhostProbeReply) :
    ∀ l ∈ ghostProbeBody r, l ≠ MemoryWire.closeLine ∧ l ≠ MemoryWire.openLine ∧ ¬ ("SYSTEM:".toList <+: l) := by
  intro l hl
  obtain ⟨t, rfl⟩ := ghostProbeBody_prefixed r l hl
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e : MemoryWire.closeLine.head? = some '<' := by decide +kernel
    have := congrArg List.head? h
    rw [e] at this; simp at this
  · intro h
    have e : MemoryWire.openLine.head? = some '<' := by decide +kernel
    have := congrArg List.head? h
    rw [e] at this; simp at this
  · intro hp
    have := MemoryWire.prefix_head (p := "SYSTEM:".toList) (c := 'S') (by decide +kernel) rfl hp
    cases this

/-! ## 3. `memory_probe` Tool Port (`ToolPorts.ToolPortM`) -/

def probeName : String := "memory_probe"

structure ProbeArgs where
  bank      : Option String := none
  query     : String
  engine    : String := "auto"
  questions : List ProbeQuestion := []
  deriving DecidableEq, Repr

private def parseProbeQuestion (j : Json) : Option ProbeQuestion := do
  let id ← entryFieldStr j "id"
  let prompt ← entryFieldStr j "prompt"
  let opts ← match j.getObjVal? "options" with
    | .ok (.arr a) =>
      let ss := a.toList.filterMap fun v => match v with | .str s => if s != "" then some s else none | _ => none
      if ss.isEmpty then none else some ss
    | _ => none
  pure { id := id, prompt := prompt, options := opts }

def probeArgsOfJson (j : Json) : Option ProbeArgs := do
  let q ← entryFieldStr j "query"
  let bank := entryFieldStr j "bank"
  let engine := (entryFieldStr j "engine").getD "auto"
  if engine != "auto" && engine != "A" && engine != "C" then none
  else
    let qs ← match j.getObjVal? "questions" with
      | .error _ => some []
      | .ok .null => some []
      | .ok (.arr a) =>
        let parsed := a.toList.filterMap parseProbeQuestion
        if parsed.length == a.size then some parsed else none
      | .ok _ => none
    pure { bank := bank, query := q, engine := engine, questions := qs }

def probeArgsOf (args : String) : Option ProbeArgs :=
  (Json.parse args).toOption.bind probeArgsOfJson

def probeValid (j : Json) : Bool := (probeArgsOfJson j).isSome

def probeFunction : Json :=
  Json.mkObj [
    ("name", .str probeName),
    ("description", "Interrogate archived session epochs via Ghost Rehydration (POST /ghost-probe). Use open-ended `query` (Approach A) or add 2-4 structured multiple-choice `questions` (Approach C) to recover ruled-out paths, subtle clues, and prior session nuance."),
    ("parameters", Json.mkObj [
      ("type", "object"),
      ("properties", Json.mkObj [
        ("query", Json.mkObj [("type", "string"), ("description", "The question or symptom to probe across past session epochs.")]),
        ("bank", Json.mkObj [("type", "string"), ("description", "Optional memory bank (defaults to first attached bank).")]),
        ("engine", Json.mkObj [("type", "string"), ("description", "Optional engine selector: auto, A (open funnel), or C (MCQ cascade).")]),
        ("questions", Json.mkObj [
          ("type", "array"),
          ("description", "Optional 2-4 structured multiple-choice questions [{id, prompt, options}] for Approach C probing."),
          ("items", Json.mkObj [
            ("type", "object"),
            ("properties", Json.mkObj [
              ("id", Json.mkObj [("type", "string")]),
              ("prompt", Json.mkObj [("type", "string")]),
              ("options", Json.mkObj [("type", "array"), ("items", Json.mkObj [("type", "string")])])
            ]),
            ("required", Json.arr #["id", "prompt", "options"])
          ])
        ])
      ]),
      ("required", Json.arr #["query"])
    ])
  ]

def probeSchema : Json :=
  Json.mkObj [("type", "function"), ("function", probeFunction)]

def badProbeLine : String := s!"({probeName}: requires non-empty `query` and valid optional `engine`/`questions`)"

/-- Resolve target bank for a probe against attached banks (`none` if out of scope). -/
def resolveProbeBank (attached : List String) (reqBank : Option String) : Option String :=
  match reqBank with
  | some b => if attached.contains b then some b else none
  | none => attached.head?

/-- Execute one `memory_probe` tool call over `post`. -/
def probeCall {m : Type → Type} [Monad m] (post : String → m (Except String String))
    (append : LungSpec.Entry → m Unit) (say' : String → m Unit) (c : Config) (args : String) : m (Bool × String) :=
  match probeArgsOf args with
  | none => pure (false, badProbeLine)
  | some a =>
    match resolveProbeBank c.banks a.bank with
    | none => do
      append (toolUnavailableRec probeName .scope)
      say' (sayToolFailure probeName .scope)
      pure (false, s!"({probeName} unavailable: scope)")
    | some bank =>
      let req : GhostProbeRequest := { bank := bank, query := a.query, engine := a.engine, questions := a.questions }
      do
        match ← post req.toJson.compress with
        | .error e =>
          let r := MemoryRun.reasonOfError e
          append (toolUnavailableRec probeName r)
          say' (sayToolFailure probeName r)
          pure (false, s!"({probeName} unavailable: {r.word})")
        | .ok body =>
          match Json.parse body with
          | .error _ =>
            append (toolUnavailableRec probeName .malformed)
            say' (sayToolFailure probeName .malformed)
            pure (false, s!"({probeName} unavailable: malformed)")
          | .ok j =>
            match decodeGhostProbe j with
            | none =>
              append (toolUnavailableRec probeName .malformed)
              say' (sayToolFailure probeName .malformed)
              pure (false, s!"({probeName} unavailable: malformed)")
            | some rep =>
              if rep.degraded then
                pure (true, s!"({probeName}: degraded: {rep.reason})")
              else
                match renderGhostProbe rep with
                | some blk => pure (true, blk)
                | none => pure (true, s!"({probeName}: no matching epoch clues; visible_epochs={rep.visibleEpochCount})")

/-- **`memory_probe`** as a generic `ToolPortM m`. -/
def probePortM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (conn : m (MemoryRun.PostM m)) (c : Config) (append : LungSpec.Entry → m Unit) (say' : String → m Unit) :
    ToolPorts.ToolPortM m where
  name := probeName
  schema := probeSchema
  valid := probeValid
  run args :=
    tryCatch (do probeCall (← conn) append say' c args)
      (fun _ => pure (false, failedLine))

/-! ## 4. Ambient Pre-Turn Trigger (Paper 2 §3) -/

/-- Pure ambient gate: fire a pre-turn Approach A ghost probe on ongoing/post-compaction turns
    (`mo = .round`) when memory is on with at least one attached bank and a non-empty prompt. -/
def ambientProbeBank (w : Option Wiring) (mo : Moment) (msg : String) : Option (Wiring × String) :=
  match mo, w with
  | .round, some x =>
    if !x.config.on || msg == "" then none
    else
      match x.config.banks.head? with
      | none => none
      | some b => some (x, b)
  | _, _ => none

/-- Execute a best-effort pre-turn ambient `POST /ghost-probe` (Approach A).
    Returns `some fencedBlock` only when the provider replies with non-degraded, non-empty clues/answers. -/
def ambientProbeCall {m : Type → Type} [Monad m] (post : String → m (Except String String))
    (bank msg : String) : m (Option String) := do
  let req : GhostProbeRequest := { bank := bank, query := msg, engine := "A", questions := [] }
  match ← post req.toJson.compress with
  | .error _ => pure none
  | .ok body =>
    match Json.parse body with
    | .error _ => pure none
    | .ok j => pure ((decodeGhostProbe j).bind renderGhostProbe)

theorem ambientProbeBank_none (mo : Moment) (msg : String) : ambientProbeBank none mo msg = none := by cases mo <;> rfl

theorem ambientProbeBank_commission (w : Option Wiring) (msg : String) : ambientProbeBank w .commission msg = none := rfl

/-! ## Non-vacuity witnesses (`decide +kernel`) -/

example :
    splitClassifiedEpochs [.turn "user" "hi", .turn "assistant" "hello"]
      = [(0, [{ role := "user", content := "hi", turnIndex := 0 },
              { role := "assistant", content := "hello", turnIndex := 1 }])] := by
  decide +kernel

example :
    splitClassifiedEpochs [.turn "user" "a", .boundary, .turn "user" "b"]
      = [(0, [{ role := "user", content := "a", turnIndex := 0 }]),
         (1, [{ role := "user", content := "b", turnIndex := 0 }])] := by
  decide +kernel

example :
    renderGhostProbe { engine := "C", visibleEpochCount := 2, answers := [], clues := [], escalated := [], citations := [], degraded := true, reason := "feature_disabled" }
      = none := by
  decide +kernel

example :
    (renderGhostProbe { engine := "C", visibleEpochCount := 3, answers := ["Q1=B (p=0.95)"], clues := ["staging jitter disabled"], escalated := [], citations := ["ep_14#61"], degraded := false, reason := "" }).isSome
      = true := by
  decide +kernel

example :
    probeValid (Json.mkObj [("query", "burst timeouts"), ("engine", "C"),
      ("questions", Json.arr #[Json.mkObj [("id", "q1"), ("prompt", "DB locks tested?"), ("options", Json.arr #["confirmed", "ruled_out"])]])])
      = true := by
  decide +kernel

end LungSpec.QueryableMemory
