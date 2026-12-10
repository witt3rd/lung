import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.Outcome
import LungSpec.Codec
import LungSpec.Session
import LungSpec.MemoryNote
import LungSpec.MemoryRecallJudge

/-! # LungSpec.MemoryReflect: session facts projection, fail-closed candidate decoding, and reflection lifecycle (slice 15, decision 0076; unwired)

`MemoryRetain` writes three verbatim run artifacts (`brief`, `outcome`, `report`). Decision 0076 replaces that with
**reflective retain**: at a run's end, a reflection call reads typed `SessionFacts` projected from the journal and
formulates candidate `MemoryNote.Note`s.

* **Structural exclusion of raw tool/reasoning (`SessionFacts`, `factsOf`, `factsJson`, `factsJson_keys`)**:
  `SessionFacts` has a closed set of typed fields (`runId`, `brief`, `project`, `className`, `outcomeTag`,
  `outcomeKind`, `report`, `gates`, `rounds`, `failures`, `recalled`) and **no field** for raw tool output, tool
  citations, or model reasoning. `factsOf` reads only named typed journal records (`"outcome"`, `"gate_result"`,
  `Session.roundKind`, `"run_failed"`, `"memory.recall_judged"`, and `SEvent.gateDone`/`SEvent.llmFailed`); `put`,
  `header`, `toolDone`, `llmReply`, `deliver`, and unknown record kinds are ignored (`factsOf_ignores_put_tool_reasoning`).
* **Fail-closed candidate decoding (`decodeCandidates`, `decodeCandidates_garbage`)**:
  The reflector's JSON reply is decoded against a fixed schema (`{"candidates": [...]}`); non-JSON, missing/wrong-type
  fields, unknown `kind`/`bank`/`decays`/`evidence` tokens, or malformed entries yield `[]` (no partial or guessed parse).
* **Evidence resolution (`candidatesOf`, `candidates_resolve`)**:
  Each decoded `RawNote` passes through `MemoryNote.Note.ofRaw? (facts.toNoteFacts)`; every surviving `Note` has
  non-empty admission fields and every evidence pointer resolves in `SessionFacts`.
* **Reflection lifecycle & replay (`reflectDue`, `reflectActs`, `replayReflectEffs`, `replay_never_reflects`)**:
  Reflection runs only when switched on, after a typed outcome other than `needsClarification` (`reflect_after_outcome`,
  `reflect_clarification_none`), and never when off (`reflect_off`). Its stored result (`memory.reflected` or
  `memory.reflect_failed`) is journaled before any judgment (`reflected_before_judged`), and recovery/replay never
  re-issues a reflector model call (`replay_never_reflects`).

incubating: candidate vbm-memory-judge.
Unwired: nothing in `impl/` imports this module yet. Pure: no I/O, no clock, no float, no regex, no word list, no cap. -/

open LeanJson.Compat

namespace LungSpec.MemoryReflect
open LungSpec.Records (mkObj_get)
open LungSpec.MemoryNote

/-! ## Typed journal highlights and SessionFacts -/

/-- Typed gate result projected from `"gate_result"` records or `SEvent.gateDone`. -/
structure GateFact where
  name : String
  passed : Bool
  deriving DecidableEq, Repr

/-- Typed round highlight projected from `Session.roundKind` records. -/
structure RoundFact where
  n : Nat
  outcomeTag : String
  deriving DecidableEq, Repr

/-- Typed failure highlight projected from `"run_failed"` records or `SEvent.llmFailed`. -/
structure FailureFact where
  kind : String
  deriving DecidableEq, Repr

/-- Typed recalled-note summary projected from `"memory.recall_judged"` records (no raw tool output). -/
structure RecalledFact where
  n : Nat
  bank : String
  id : String
  injected : Bool
  deriving DecidableEq, Repr

/-- **Closed typed session facts** (decision 0076 §3.2):
    Has NO field for raw tool output, tool-result citations, or model reasoning. -/
structure SessionFacts where
  runId : String
  brief : String
  project : String
  className : String
  outcomeTag : Option VbmWork.Tag := none
  outcomeKind : Option VbmWork.Kind := none
  report : String := ""
  gates : List GateFact := []
  rounds : List RoundFact := []
  failures : List FailureFact := []
  recalled : List RecalledFact := []
  deriving DecidableEq, Repr

/-- Convert `SessionFacts` to `MemoryNote.Facts` for `Note.ofRaw?` evidence resolution. -/
def SessionFacts.toNoteFacts (f : SessionFacts) : MemoryNote.Facts :=
  { runId := f.runId
    hasBrief := nonEmptyField f.brief
    hasOutcome := f.outcomeTag.isSome
    hasReport := nonEmptyField f.report
    gates := f.gates.map (·.name)
    rounds := f.rounds.map (·.n)
    failures := f.failures.map (·.kind)
    recalledNotes := f.recalled.map (·.n) }

/-- Fixed JSON key list of `factsJson`. Excludes tool output and reasoning by construction. -/
def factsJsonKeys : List String :=
  [ "run_id", "brief", "project", "class", "outcome", "report"
  , "gates", "rounds", "failures", "recalled" ]

private def outcomeToJson (tag : Option VbmWork.Tag) (kind : Option VbmWork.Kind) : Json :=
  match tag with
  | none => Json.null
  | some t =>
    Json.mkObj
      [ ("tag", .str t.name)
      , ("kind", match kind with | some k => .str k.name | none => Json.null) ]

/-- Project `SessionFacts` to the closed JSON object sent to the reflector model. -/
def factsJson (f : SessionFacts) : Json :=
  Json.mkObj
    [ ("run_id", .str f.runId)
    , ("brief", .str f.brief)
    , ("project", .str f.project)
    , ("class", .str f.className)
    , ("outcome", outcomeToJson f.outcomeTag f.outcomeKind)
    , ("report", .str f.report)
    , ("gates", .arr (f.gates.map fun g =>
        Json.mkObj [("name", .str g.name), ("passed", .bool g.passed)]).toArray)
    , ("rounds", .arr (f.rounds.map fun r =>
        Json.mkObj [("n", (r.n : Json)), ("outcome_tag", .str r.outcomeTag)]).toArray)
    , ("failures", .arr (f.failures.map fun fl =>
        Json.mkObj [("kind", .str fl.kind)]).toArray)
    , ("recalled", .arr (f.recalled.map fun rc =>
        Json.mkObj [("n", (rc.n : Json)), ("bank", .str rc.bank), ("id", .str rc.id), ("injected", .bool rc.injected)]).toArray)
    ]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_get_none (l : List (String × Json)) (k : String)
    (hne : ∀ p ∈ l, p.1 ≠ k) : (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
    intro m rest hm hne'
    induction rest generalizing m with
    | nil => exact hm
    | cons p t ih =>
      rw [List.foldl_cons]
      apply ih
      · change SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
        rw [lookup_insertEntry_ne (Ne.symm (hne' p (List.mem_cons_self ..)))]
        exact hm
      · intro q hq; exact hne' q (List.mem_cons_of_mem _ hq)
  have hnone : (SMap.ofList l).get? k = none := go SMap.empty l rfl hne
  change (match (SMap.ofList l).get? k with
    | some v => pure v | none => throw s!"property not found: {k}") = Except.error s!"property not found: {k}"
  rw [hnone]; rfl

/-- **Fixed key list**: `factsJson` contains `factsJsonKeys` and has no `tool_output` or `reasoning` keys. -/
theorem factsJson_keys (f : SessionFacts) :
    (factsJson f).getObjVal? "run_id" = .ok (.str f.runId) ∧
    (factsJson f).getObjVal? "brief" = .ok (.str f.brief) ∧
    (factsJson f).getObjVal? "project" = .ok (.str f.project) ∧
    (factsJson f).getObjVal? "class" = .ok (.str f.className) ∧
    (factsJson f).getObjVal? "report" = .ok (.str f.report) ∧
    (factsJson f).getObjVal? "tool_output" = .error "property not found: tool_output" ∧
    (factsJson f).getObjVal? "reasoning" = .error "property not found: reasoning" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mkObj_get _ factsJsonKeys rfl (by decide) (by simp)
  · exact mkObj_get _ factsJsonKeys rfl (by decide) (by simp)
  · exact mkObj_get _ factsJsonKeys rfl (by decide) (by simp)
  · exact mkObj_get _ factsJsonKeys rfl (by decide) (by simp)
  · exact mkObj_get _ factsJsonKeys rfl (by decide) (by simp)
  · apply mkObj_get_none
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h <;> simp [h]
  · apply mkObj_get_none
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-! ## Projecting SessionFacts from typed journal records -/

private def decodeGateRecord? (j : Json) : Option GateFact := do
  let name ← (j.getObjVal? "name").toOption.bind (·.getStr?.toOption)
  let passed ← (j.getObjVal? "passed").toOption.bind (·.getBool?.toOption)
  pure ⟨name, passed⟩

private def decodeFailureRecord? (j : Json) : Option String :=
  (j.getObjVal? "kind").toOption.bind (·.getStr?.toOption)

private def decodeRecalledRecord? (j : Json) : Option (List RecalledFact) := do
  let cands ← ((j.getObjVal? "candidates").toOption.bind (·.getArr?.toOption)).map (·.toList)
  let injArr ← ((j.getObjVal? "injected").toOption.bind (·.getArr?.toOption)).map (·.toList)
  let injIdxs ← injArr.mapM (fun x => x.getNat?.toOption)
  cands.mapM fun c => do
    let n ← (c.getObjVal? "n").toOption.bind (·.getNat?.toOption)
    let bank ← (c.getObjVal? "bank").toOption.bind (·.getStr?.toOption)
    let id ← (c.getObjVal? "id").toOption.bind (·.getStr?.toOption)
    pure ⟨n, bank, id, injIdxs.contains n⟩

private def outcomeKindOf : VbmWork.Outcome → Option VbmWork.Kind
  | .blocked k _ _ => some k
  | _ => none

/-- Step `SessionFacts` over one journal `Entry`.
    Only reads named typed records (`"outcome"`, `"gate_result"`, `Session.roundKind`, `"run_failed"`,
    `"memory.recall_judged"`) and typed `SEvent.gateDone`/`SEvent.llmFailed`.
    Ignores `put` (stored tool output/texts), `header`, `toolDone`, `llmReply`, `deliver`, and unknown records. -/
def stepFacts (f : SessionFacts) : Entry → SessionFacts
  | .record k raw =>
    match Json.parse raw |>.toOption with
    | none => f
    | some j =>
      if k == "outcome" then
        match Outcome.decode j with
        | some o => { f with outcomeTag := some o.tag, outcomeKind := outcomeKindOf o }
        | none => f
      else if k == "gate_result" then
        match decodeGateRecord? j with
        | some g => { f with gates := f.gates ++ [g] }
        | none => f
      else if k == Session.roundKind then
        match Outcome.decode j with
        | some o => { f with rounds := f.rounds ++ [⟨f.rounds.length + 1, o.tag.name⟩] }
        | none => f
      else if k == "run_failed" then
        match decodeFailureRecord? j with
        | some fk => { f with failures := f.failures ++ [⟨fk⟩] }
        | none => f
      else if k == "memory.recall_judged" then
        match decodeRecalledRecord? j with
        | some rs => { f with recalled := rs }
        | none => f
      else f
  | .ev (.gateDone pass _ _) _ =>
    { f with gates := f.gates ++ [⟨"gate", pass⟩] }
  | .ev (.llmFailed pf) _ =>
    { f with failures := f.failures ++ [⟨nameOf providerClasses pf.cls⟩] }
  | _ => f

/-- Project `SessionFacts` from initial run metadata (`runId`, `brief`, `project`, `className`, `report`)
    and the run's journal entries. -/
def factsOf (runId brief project className report : String) (es : List Entry) : SessionFacts :=
  es.foldl stepFacts
    { runId := runId
      brief := brief
      project := project
      className := className
      report := report }

/-- **Raw tool outputs, stored `put` texts, headers, `toolDone`, and `llmReply` never enter `SessionFacts`**. -/
theorem factsOf_ignores_put_tool_reasoning (f : SessionFacts) (h sz : Nat) (txt : String)
    (tr : ToolResult) (p : Payload) (u : Nat) (cs : List ToolCall) (trunc : Bool) :
    stepFacts f (.put h txt) = f ∧
    stepFacts f (.header txt) = f ∧
    stepFacts f (.ev (.toolDone tr h sz) none) = f ∧
    stepFacts f (.ev (.llmReply p u cs trunc) none) = f :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Fail-closed candidate note decoder -/

private def reqStr? (j : Json) (k : String) : Option String :=
  (j.getObjVal? k).toOption.bind (·.getStr?.toOption)

private def reqNat? (j : Json) (k : String) : Option Nat :=
  (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

private def decodeEvidenceRef? (j : Json) : Option EvidenceRef := do
  let kind ← reqStr? j "what"
  match kind with
  | "brief" => some .brief
  | "outcome" => some .outcome
  | "report" => some .report
  | "gate" => .gate <$> reqStr? j "name"
  | "round" => .round <$> reqNat? j "n"
  | "failure" => .failure <$> reqStr? j "kind"
  | "recalled_note" => .recalledNote <$> reqNat? j "n"
  | _ => none

private def decodeEvidence? (j : Json) : Option Evidence := do
  let runId ← reqStr? j "run_id"
  let what ← decodeEvidenceRef? j
  pure ⟨runId, what⟩

private def decodeDecay? (j : Json) : Option Decay := do
  let kind ← reqStr? j "decays"
  match kind with
  | "durable" => some .durable
  | "state" => some .state
  | "until" =>
    let dStr ← reqStr? j "until_date"
    .untilDate <$> parseDate? dStr
  | _ => none

private def decodeRawNote? (j : Json) : Option RawNote := do
  let stmt ← reqStr? j "statement"
  let aw ← reqStr? j "applies_when"
  let tr ← reqStr? j "target_role"
  let dd ← reqStr? j "do_differently"
  let kindStr ← reqStr? j "kind"
  let kind ← Kind.ofWord? kindStr
  let bankStr ← reqStr? j "bank"
  let bank ← Target.ofWord? bankStr
  let conf ← reqNat? j "confidence"
  let decays ← decodeDecay? j
  let evArr ← ((j.getObjVal? "evidence").toOption.bind (·.getArr?.toOption)).map (·.toList)
  let ev ← evArr.mapM decodeEvidence?
  pure
    { statement := stmt
      appliesWhen := aw
      targetRole := tr
      doDifferently := dd
      evidence := ev
      kind := kind
      bank := bank
      confidence := conf
      decays := decays }

/-- **Fail-closed candidate decoder**: parses the reflector's JSON reply (`{"candidates": [...]}`).
    Any non-JSON text, missing/wrong-type field, unknown enum, or malformed entry returns `[]`
    (no partial or guessed parse). -/
def decodeCandidates (reply : String) : List RawNote :=
  match Json.parse reply |>.toOption with
  | none => []
  | some j =>
    match (j.getObjVal? "candidates").toOption.bind (·.getArr?.toOption) with
    | none => []
    | some arr =>
      match arr.toList.mapM decodeRawNote? with
      | some notes => notes
      | none => []

/-- **Garbage fails closed**: non-JSON or malformed replies decode to `[]`. -/
theorem decodeCandidates_garbage (s : String) (h : (Json.parse s).toOption = none) :
    decodeCandidates s = [] := by
  simp [decodeCandidates, h]

/-- **Resolve and validate candidates against `SessionFacts`**:
    keeps only candidates whose admission fields are non-empty and whose every `Evidence` resolves in `facts`. -/
def candidatesOf (facts : SessionFacts) (reply : String) : List Note :=
  (decodeCandidates reply).filterMap (Note.ofRaw? facts.toNoteFacts)

/-- **Every candidate returned by `candidatesOf` resolves its evidence against `facts`**. -/
theorem candidates_resolve (facts : SessionFacts) (reply : String) (n : Note)
    (hn : n ∈ candidatesOf facts reply) :
    ∀ e ∈ n.evidence, facts.toNoteFacts.has e = true := by
  unfold candidatesOf at hn
  obtain ⟨raw, _, hraw⟩ := List.mem_filterMap.1 hn
  exact ofRaw_some_resolves facts.toNoteFacts raw n hraw

/-! ## Reflection lifecycle, journal order, and replay_never_reflects -/

/-- Whether reflection is due: switch is on, typed outcome is present and is not `needsClarification`. -/
def reflectDue (on : Bool) (facts : SessionFacts) : Bool :=
  match facts.outcomeTag with
  | none => false
  | some .needsClarification => false
  | some _ => on

/-- Reflection only runs when switched on and after a non-clarification outcome. -/
theorem reflect_after_outcome (on : Bool) (facts : SessionFacts) :
    reflectDue on facts = true →
      on = true ∧ ∃ t, facts.outcomeTag = some t ∧ t ≠ .needsClarification := by
  intro h
  unfold reflectDue at h
  cases ht : facts.outcomeTag with
  | none => simp [ht] at h
  | some t =>
    cases t <;> simp [ht] at h
    · exact ⟨h, .done, rfl, by decide⟩
    · exact ⟨h, .doneWithAssumptions, rfl, by decide⟩
    · exact ⟨h, .blocked, rfl, by decide⟩

/-- A clarification outcome never triggers reflection. -/
theorem reflect_clarification_none (on : Bool) (facts : SessionFacts)
    (h : facts.outcomeTag = some .needsClarification) :
    reflectDue on facts = false := by
  simp [reflectDue, h]

/-- Switch off gives no reflection. -/
theorem reflect_off (facts : SessionFacts) :
    reflectDue false facts = false := by
  cases ht : facts.outcomeTag with
  | none => simp [reflectDue, ht]
  | some t => cases t <;> simp [reflectDue, ht]

/-- Journal record kinds for reflection persistence. -/
def reflectedKind : String := "memory.reflected"
def reflectFailedKind : String := "memory.reflect_failed"

/-- Effects and facts of the reflection + judgment lifecycle. -/
inductive ReflectAct where
  | effReflect (facts : SessionFacts)
  | factReflected (notes : List Note)
  | factReflectFailed (reason : String)
  | effJudge (note : Note)
  deriving DecidableEq, Repr

/-- Journal acts for a reflection pass when due: model call -> stored terminal record -> judge calls. -/
def reflectActs (on : Bool) (facts : SessionFacts) (notes : Option (List Note)) : List ReflectAct :=
  if reflectDue on facts then
    match notes with
    | some ns => [.effReflect facts, .factReflected ns] ++ ns.map .effJudge
    | none => [.effReflect facts, .factReflectFailed "reflect_failed"]
  else []

/-- **Stored before judged**: when reflection succeeds, `factReflected` appears in `reflectActs` before any
    `effJudge` effect. -/
theorem reflected_before_judged (on : Bool) (facts : SessionFacts) (ns : List Note)
    (hdue : reflectDue on facts = true) (n : Note) (hn : n ∈ ns) :
    ∃ p q s, reflectActs on facts (some ns) = p ++ .factReflected ns :: (q ++ .effJudge n :: s) := by
  have hmem : ReflectAct.effJudge n ∈ ns.map ReflectAct.effJudge := List.mem_map_of_mem hn
  obtain ⟨q', s', hns⟩ := List.append_of_mem hmem
  refine ⟨[.effReflect facts], q', s', ?_⟩
  simp [reflectActs, hdue, hns]

/-- Whether a journal already holds a reflection terminal fact (`memory.reflected` or `memory.reflect_failed`). -/
def hasReflectedFact (es : List Entry) : Bool :=
  es.any fun e =>
    match e with
    | .record k _ => k == reflectedKind || k == reflectFailedKind
    | _ => false

/-- What recovery performs for reflection: if `hasReflectedFact` is already true, recovery issues **no**
    reflector model call (a model call is neither idempotent nor free). -/
def replayReflectEffs (on : Bool) (facts : SessionFacts) (es : List Entry) : List ReflectAct :=
  if hasReflectedFact es then []
  else if reflectDue on facts then [.effReflect facts]
  else []

/-- **Replay never reflects**: if the journal already has `memory.reflected` or `memory.reflect_failed`,
    recovery emits no `effReflect` call. -/
theorem replay_never_reflects (on : Bool) (facts : SessionFacts) (es : List Entry)
    (h : hasReflectedFact es = true) :
    replayReflectEffs on facts es = [] := by
  simp [replayReflectEffs, h]

/-- If `memory.reflected` is in the journal, `hasReflectedFact` is true and replay never reflects. -/
theorem replay_never_reflects_of_reflected (on : Bool) (facts : SessionFacts) (es : List Entry) (j : String)
    (hm : Entry.record reflectedKind j ∈ es) :
    replayReflectEffs on facts es = [] := by
  apply replay_never_reflects
  unfold hasReflectedFact
  rw [List.any_eq_true]
  exact ⟨.record reflectedKind j, hm, by simp [reflectedKind]⟩

/-! ## Non-vacuity witnesses -/

private def wFacts : SessionFacts :=
  { runId := "run-99"
    brief := "fix tier1 failure"
    project := "lung"
    className := "engineer"
    outcomeTag := some .done
    report := "fixed"
    gates := [⟨"tier1", false⟩] }

private def wReplyGood : String :=
  "{\"candidates\":[{\"statement\":\"given is reserved in Lean 4.35\",\"applies_when\":\"writing Lean params\",\"target_role\":\"engineer\",\"do_differently\":\"use supplied\",\"kind\":\"fact\",\"bank\":\"class\",\"confidence\":900,\"decays\":\"durable\",\"evidence\":[{\"run_id\":\"run-99\",\"what\":\"gate\",\"name\":\"tier1\"}]}]}"

private def wReplyBadEv : String :=
  "{\"candidates\":[{\"statement\":\"given is reserved in Lean 4.35\",\"applies_when\":\"writing Lean params\",\"target_role\":\"engineer\",\"do_differently\":\"use supplied\",\"kind\":\"fact\",\"bank\":\"class\",\"confidence\":900,\"decays\":\"durable\",\"evidence\":[{\"run_id\":\"run-99\",\"what\":\"gate\",\"name\":\"nonexistent\"}]}]}"

private def wReplyGarbage : String := "not json at all"

#guard wFacts.runId == "run-99" && wFacts.gates == [⟨"tier1", false⟩] && wFacts.outcomeTag == some .done
#guard (candidatesOf wFacts wReplyGood).length == 1
#guard (candidatesOf wFacts wReplyBadEv) == []
#guard (decodeCandidates wReplyGarbage) == []

theorem witness_replay_never_reflects :
    replayReflectEffs true wFacts [.record reflectedKind "{}"] = [] := by
  decide

end LungSpec.MemoryReflect
