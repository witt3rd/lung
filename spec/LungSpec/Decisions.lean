import LeanJson.Compat
/-! # LungSpec.Decisions: typed decision records and links (decision 0080, `docs/studies/state-db/schema.md` §2.1–2.2), **unwired**

Pure specification of `lung.decisions` and `lung.decision_links`:
* `ScopeType` (`tenant | organisation | portfolio | project`)
* `DecisionStatus` (`proposed | accepted | superseded | rejected`)
* `DecisionLinkKind` (`supersedes | amends | builds_on`)
* `DecisionSections` (`context`, `decision`, `consequences`, `open_questions`, `alternatives_considered`)
* `DecisionRecord` and `DecisionLink`, with canonical JSON encoders/decoders and invariants:
  - `accepted_requires_decided`: an `accepted` decision must carry both `decided_at` and `decided_by`.
  - `self_link_refused`: a `DecisionLink` cannot have `from_decision_id = to_decision_id`.

Nothing imports it yet; no `impl/` binds it. Generic: no project, host, or person is named. -/
namespace LungSpec.Decisions
open LeanJson.Compat

/-- Organisational scope of a decision. -/
inductive ScopeType where
  | tenant | organisation | portfolio | project
  deriving DecidableEq, Repr

def ScopeType.toString : ScopeType → String
  | .tenant => "tenant"
  | .organisation => "organisation"
  | .portfolio => "portfolio"
  | .project => "project"

def ScopeType.ofString? : String → Option ScopeType
  | "tenant" => some .tenant
  | "organisation" => some .organisation
  | "portfolio" => some .portfolio
  | "project" => some .project
  | _ => none

/-- Lifecycle status of a decision record. -/
inductive DecisionStatus where
  | proposed | accepted | superseded | rejected
  deriving DecidableEq, Repr

def DecisionStatus.toString : DecisionStatus → String
  | .proposed => "proposed"
  | .accepted => "accepted"
  | .superseded => "superseded"
  | .rejected => "rejected"

def DecisionStatus.ofString? : String → Option DecisionStatus
  | "proposed" => some .proposed
  | "accepted" => some .accepted
  | "superseded" => some .superseded
  | "rejected" => some .rejected
  | _ => none

/-- Directed relationship kind between two decisions. -/
inductive DecisionLinkKind where
  | supersedes | amends | buildsOn
  deriving DecidableEq, Repr

def DecisionLinkKind.toString : DecisionLinkKind → String
  | .supersedes => "supersedes"
  | .amends => "amends"
  | .buildsOn => "builds_on"

def DecisionLinkKind.ofString? : String → Option DecisionLinkKind
  | "supersedes" => some .supersedes
  | "amends" => some .amends
  | "builds_on" => some .buildsOn
  | _ => none

/-- Structured prose sections of a decision record. -/
structure DecisionSections where
  context : String
  decision : String
  consequences : String
  openQuestions : String
  alternativesConsidered : String
  deriving DecidableEq, Repr

def DecisionSections.fields (s : DecisionSections) : List (String × Json) :=
  [ ("context", .str s.context)
  , ("decision", .str s.decision)
  , ("consequences", .str s.consequences)
  , ("open_questions", .str s.openQuestions)
  , ("alternatives_considered", .str s.alternativesConsidered) ]

def DecisionSections.toJson (s : DecisionSections) : Json :=
  Json.mkObj s.fields

def DecisionSections.ofJson (j : Json) : Except String DecisionSections := do
  let context ← j.getObjValAs? String "context"
  let decision ← j.getObjValAs? String "decision"
  let consequences ← j.getObjValAs? String "consequences"
  let openQuestions ← j.getObjValAs? String "open_questions"
  let alternativesConsidered ← j.getObjValAs? String "alternatives_considered"
  pure { context, decision, consequences, openQuestions, alternativesConsidered }

/-- Typed audit-trail row of `lung.decisions`. -/
structure DecisionRecord where
  decisionId : String
  decisionNumber : Nat
  scopeType : ScopeType
  scopeId : String
  areas : List String
  title : String
  status : DecisionStatus
  decidedAt : Option String := none
  decidedBy : Option String := none
  sections : DecisionSections
  designDocRefs : List String := []
  deriving DecidableEq, Repr

/-- Well-formedness predicate: accepted decisions must have both `decidedAt` and `decidedBy`. -/
def DecisionRecord.wf (r : DecisionRecord) : Bool :=
  r.status != .accepted || (r.decidedAt.isSome && r.decidedBy.isSome)

private def optStrJson : Option String → Json
  | some s => .str s
  | none => .null

private def optStrOfJson (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .ok .null => pure none
  | .ok (.str s) => pure (some s)
  | .ok _ => throw s!"{k}: expected string or null"
  | .error _ => pure none

private def strListOfJson (j : Json) (k : String) : Except String (List String) := do
  let v ← j.getObjVal? k
  let arr ← v.getArr?
  arr.toList.mapM Json.getStr?

def DecisionRecord.fields (r : DecisionRecord) : List (String × Json) :=
  [ ("decision_id", .str r.decisionId)
  , ("decision_number", toJson r.decisionNumber)
  , ("scope_type", .str r.scopeType.toString)
  , ("scope_id", .str r.scopeId)
  , ("areas", Json.arr (r.areas.map Json.str).toArray)
  , ("title", .str r.title)
  , ("status", .str r.status.toString)
  , ("decided_at", optStrJson r.decidedAt)
  , ("decided_by", optStrJson r.decidedBy)
  , ("sections", r.sections.toJson)
  , ("design_doc_refs", Json.arr (r.designDocRefs.map Json.str).toArray) ]

/-- Canonical JSON encoder; refuses accepted decisions missing `decided_at` or `decided_by`. -/
def encodeDecisionRecord (r : DecisionRecord) : Except String Json := do
  if !r.wf then
    throw "accepted decision requires decided_at and decided_by"
  pure (Json.mkObj r.fields)

/-- Canonical JSON decoder; enforces closed enums and `accepted` decided-metadata invariant. -/
def decodeDecisionRecord (j : Json) : Except String DecisionRecord := do
  let decisionId ← j.getObjValAs? String "decision_id"
  let decisionNumber ← j.getObjValAs? Nat "decision_number"
  let stStr ← j.getObjValAs? String "scope_type"
  let scopeType ← match ScopeType.ofString? stStr with
    | some s => pure s
    | none => throw s!"unknown scope_type: {stStr}"
  let scopeId ← j.getObjValAs? String "scope_id"
  let areas ← strListOfJson j "areas"
  let title ← j.getObjValAs? String "title"
  let statusStr ← j.getObjValAs? String "status"
  let status ← match DecisionStatus.ofString? statusStr with
    | some s => pure s
    | none => throw s!"unknown status: {statusStr}"
  let decidedAt ← optStrOfJson j "decided_at"
  let decidedBy ← optStrOfJson j "decided_by"
  let sections ← DecisionSections.ofJson (← j.getObjVal? "sections")
  let designDocRefs ← strListOfJson j "design_doc_refs"
  let r : DecisionRecord :=
    { decisionId, decisionNumber, scopeType, scopeId, areas, title, status,
      decidedAt, decidedBy, sections, designDocRefs }
  if !r.wf then
    throw "accepted decision requires decided_at and decided_by"
  pure r

/-- Typed directed link row of `lung.decision_links`. -/
structure DecisionLink where
  fromDecisionId : String
  toDecisionId : String
  linkKind : DecisionLinkKind
  deriving DecidableEq, Repr

def DecisionLink.wf (l : DecisionLink) : Bool :=
  l.fromDecisionId != l.toDecisionId

def DecisionLink.fields (l : DecisionLink) : List (String × Json) :=
  [ ("from_decision_id", .str l.fromDecisionId)
  , ("to_decision_id", .str l.toDecisionId)
  , ("link_kind", .str l.linkKind.toString) ]

/-- Canonical JSON encoder for `DecisionLink`; refuses self-links. -/
def encodeDecisionLink (l : DecisionLink) : Except String Json := do
  if !l.wf then
    throw "decision_link cannot reference itself"
  pure (Json.mkObj l.fields)

/-- Canonical JSON decoder for `DecisionLink`; refuses self-links and unknown link kinds. -/
def decodeDecisionLink (j : Json) : Except String DecisionLink := do
  let fromDecisionId ← j.getObjValAs? String "from_decision_id"
  let toDecisionId ← j.getObjValAs? String "to_decision_id"
  let lkStr ← j.getObjValAs? String "link_kind"
  let linkKind ← match DecisionLinkKind.ofString? lkStr with
    | some k => pure k
    | none => throw s!"unknown link_kind: {lkStr}"
  let link : DecisionLink := { fromDecisionId, toDecisionId, linkKind }
  if !link.wf then
    throw "decision_link cannot reference itself"
  pure link

/-! ## Theorems -/

theorem scopeType_roundtrip (s : ScopeType) : ScopeType.ofString? s.toString = some s := by
  cases s <;> rfl

theorem decisionStatus_roundtrip (s : DecisionStatus) : DecisionStatus.ofString? s.toString = some s := by
  cases s <;> rfl

theorem decisionLinkKind_roundtrip (k : DecisionLinkKind) : DecisionLinkKind.ofString? k.toString = some k := by
  cases k <;> rfl

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} (v' : α) (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v' l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i he; subst he; simp [SMap.lookup, hne]
      · simp only [SMap.lookup]
        split
        · rfl
        · exact lookup_insertEntry_ne v' hne t

private theorem foldl_insert_get?_of_mem {α : Type} :
    ∀ (l : List (String × α)) (m : SMap α) (k : String) (v : α),
    (l.map Prod.fst).Nodup → (k, v) ∈ l →
    (l.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v
  | [], _, _, _, _, hm => by simp at hm
  | (k', v') :: t, m, k, v, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.mem_cons] at hm ⊢
    rcases hm with h | hm
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hnotin : k ∉ t.map Prod.fst := hnd.1
      clear hnd
      suffices ∀ (t : List (String × α)) (m : SMap α), k ∉ t.map Prod.fst → m.get? k = some v →
          (t.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v from
        this t (m.insert k v) hnotin (SMap.get?_insert m k v)
      intro t' m' hnt hm'
      induction t' generalizing m' with
      | nil => exact hm'
      | cons p ps ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnt
        simp only [List.foldl_cons]
        apply ih _ hnt.2
        show SMap.lookup k (SMap.insertEntry p.1 p.2 m'.entries) = some v
        rw [lookup_insertEntry_ne p.2 hnt.1]
        exact hm'
    · exact foldl_insert_get?_of_mem t (m.insert k' v') k v hnd.2 hm

private theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have hg : (SMap.ofList l).get? k = some v := foldl_insert_get?_of_mem l SMap.empty k v hnd hm
  exact Json.getObjVal?_obj (SMap.ofList l) k v hg

private theorem getObjValD_of {j : Json} {k : String} {v : Json} (h : j.getObjVal? k = .ok v) : j.getObjValD k = v := by
  simp [Json.getObjValD, h, Except.toOption, Option.getD]

private theorem getStr_toJson (s : String) : (Json.str s).getStr? = .ok s := rfl

theorem sections_roundtrip (s : DecisionSections) : DecisionSections.ofJson s.toJson = .ok s := by
  have get : ∀ {k v}, (k, v) ∈ s.fields → s.toJson.getObjVal? k = .ok v :=
    fun hm => mkObj_get s.fields ["context", "decision", "consequences", "open_questions", "alternatives_considered"] rfl (by decide) hm
  have h1 : s.toJson.getObjValD "context" = .str s.context := getObjValD_of (get (by simp [DecisionSections.fields]))
  have h2 : s.toJson.getObjValD "decision" = .str s.decision := getObjValD_of (get (by simp [DecisionSections.fields]))
  have h3 : s.toJson.getObjValD "consequences" = .str s.consequences := getObjValD_of (get (by simp [DecisionSections.fields]))
  have h4 : s.toJson.getObjValD "open_questions" = .str s.openQuestions := getObjValD_of (get (by simp [DecisionSections.fields]))
  have h5 : s.toJson.getObjValD "alternatives_considered" = .str s.alternativesConsidered := getObjValD_of (get (by simp [DecisionSections.fields]))
  simp [DecisionSections.ofJson, Json.getObjValAs?, fromJson?, FromJson.fromJson?,
    h1, h2, h3, h4, h5, getStr_toJson, bind, Except.bind, pure, Except.pure]

theorem accepted_requires_decided (r : DecisionRecord)
    (hs : r.status = .accepted) (hm : r.decidedAt.isNone ∨ r.decidedBy.isNone) :
    ∃ err, encodeDecisionRecord r = .error err := by
  have hwf : r.wf = false := by
    cases h1 : r.decidedAt <;> cases h2 : r.decidedBy <;> simp_all [DecisionRecord.wf]
  exact ⟨_, by simp [encodeDecisionRecord, hwf]; rfl⟩

theorem self_link_refused (l : DecisionLink) (heq : l.fromDecisionId = l.toDecisionId) :
    ∃ err, encodeDecisionLink l = .error err := by
  have hwf : l.wf = false := by simp [DecisionLink.wf, heq]
  exact ⟨_, by simp [encodeDecisionLink, hwf]; rfl⟩

theorem link_roundtrip (l : DecisionLink) (hne : l.fromDecisionId ≠ l.toDecisionId) :
    (encodeDecisionLink l).bind decodeDecisionLink = .ok l := by
  have hwf : l.wf = true := by simp [DecisionLink.wf, hne]
  have get : ∀ {k v}, (k, v) ∈ l.fields → (Json.mkObj l.fields).getObjVal? k = .ok v :=
    fun hm => mkObj_get l.fields ["from_decision_id", "to_decision_id", "link_kind"] rfl (by decide) hm
  have h1 : (Json.mkObj l.fields).getObjValD "from_decision_id" = .str l.fromDecisionId := getObjValD_of (get (by simp [DecisionLink.fields]))
  have h2 : (Json.mkObj l.fields).getObjValD "to_decision_id" = .str l.toDecisionId := getObjValD_of (get (by simp [DecisionLink.fields]))
  have h3 : (Json.mkObj l.fields).getObjValD "link_kind" = .str l.linkKind.toString := getObjValD_of (get (by simp [DecisionLink.fields]))
  simp [encodeDecisionLink, decodeDecisionLink, hwf, Json.getObjValAs?, fromJson?, FromJson.fromJson?,
    h1, h2, h3, getStr_toJson, decisionLinkKind_roundtrip, bind, Except.bind, pure, Except.pure]

/-! ## Non-vacuity witnesses -/

def sampleSections : DecisionSections :=
  { context := "Operational state should live in one shared database."
  , decision := "Store decision records in lung.decisions."
  , consequences := "Concurrent workers no longer collide on numbered filenames."
  , openQuestions := ""
  , alternativesConsidered := "Keep numbered markdown files in git." }

def sampleProposed : DecisionRecord :=
  { decisionId := "00000000-0000-7000-8000-000000001001"
  , decisionNumber := 81
  , scopeType := .project
  , scopeId := "00000000-0000-7000-8000-000000000001"
  , areas := ["state-db"]
  , title := "Store decisions in Postgres"
  , status := .proposed
  , sections := sampleSections
  , designDocRefs := ["docs/studies/state-db/schema.md"] }

def sampleAccepted : DecisionRecord :=
  { sampleProposed with
    decisionId := "00000000-0000-7000-8000-000000001002"
  , decisionNumber := 82
  , status := .accepted
  , decidedAt := some "2026-11-24T00:00:00Z"
  , decidedBy := some "00000000-0000-7000-8000-000000002001" }

def sampleLink : DecisionLink :=
  { fromDecisionId := sampleAccepted.decisionId
  , toDecisionId := sampleProposed.decisionId
  , linkKind := .supersedes }

example : DecisionStatus.ofString? DecisionStatus.accepted.toString = some .accepted :=
  decisionStatus_roundtrip .accepted

example : DecisionLinkKind.ofString? DecisionLinkKind.buildsOn.toString = some .buildsOn :=
  decisionLinkKind_roundtrip .buildsOn

example : DecisionSections.ofJson sampleSections.toJson = .ok sampleSections :=
  sections_roundtrip sampleSections

example : (encodeDecisionRecord { sampleAccepted with decidedAt := none }).isOk = false := by
  have hs : ({ sampleAccepted with decidedAt := none } : DecisionRecord).status = .accepted := rfl
  have hm : ({ sampleAccepted with decidedAt := none } : DecisionRecord).decidedAt.isNone ∨
      ({ sampleAccepted with decidedAt := none } : DecisionRecord).decidedBy.isNone := Or.inl rfl
  obtain ⟨err, herr⟩ := accepted_requires_decided _ hs hm
  simp [herr, Except.isOk, Except.toBool]

example : (encodeDecisionLink { sampleLink with toDecisionId := sampleLink.fromDecisionId }).isOk = false := by
  have heq : ({ sampleLink with toDecisionId := sampleLink.fromDecisionId } : DecisionLink).fromDecisionId =
      ({ sampleLink with toDecisionId := sampleLink.fromDecisionId } : DecisionLink).toDecisionId := rfl
  obtain ⟨err, herr⟩ := self_link_refused _ heq
  simp [herr, Except.isOk, Except.toBool]

example : (encodeDecisionLink sampleLink).bind decodeDecisionLink = .ok sampleLink :=
  link_roundtrip sampleLink (by decide)

#guard ((encodeDecisionRecord sampleProposed).bind decodeDecisionRecord).toOption == some sampleProposed
#guard ((encodeDecisionRecord sampleAccepted).bind decodeDecisionRecord).toOption == some sampleAccepted

end LungSpec.Decisions
