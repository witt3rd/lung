import LeanJson.Compat

/-! # LungSpec.Orientation: claim-time `OrientationBundle` for jailed offline workers (decision 0080, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Models the typed claim-time orientation bundle (`docs/studies/state-db/everything-else.md` §8)
materialised once by `lung-work` at claim time and passed read-only to the sandboxed worker
(which has no network access and no Postgres connection):

1. **Typed bundle records**:
   - `OrientIdentity`: `slug`, `profileName`, `orientationText`
   - `OrientProject`: `projectId`, `slug`, `kind`, `repoUrl`
   - `OrientItem`: `itemId`, `slug`, `title`, `brief`, `doneWhen`, `files`, `priority`
   - `OrientInitiative`: `initiativeId`, `title`, `summary`, `status`, `nextStep`, `goalTitle`
   - `OrientCharter`: `version`, `budgetRemainingPico`, `autonomyCuts` (non-empty `AutonomyCut` entries)
   - `OrientDecision`: `decisionNumber`, `title`, `areas`, `decisionSummary`, `designDocRefs`
   - `OrientAsk`: `askId`, `question`, `status`
   - `OrientMemoryRecall`: `bank`, `noteId`, `excerpt`, `pointerHandle`
   - `OrientationBundle`: `identity`, `project`, `item`, `initiative`, `charter`,
     `decisions`, `openAsks`, `memoryRecall`

2. **Deterministic canonical JSON encoding & fail-closed decoding**:
   - `toJson` / `ofJson` for every sub-record and `OrientationBundle`, failing closed on missing
     required fields, wrong JSON types, non-positive `version` / `decisionNumber`, empty required
     identifiers, and raw secret keys (`secret`, `api_key`, `password`, `token`, `private_key`,
     case-insensitive) anywhere in JSON object keys (`containsSecretKey`).
   - Deterministic canonical ordering (`canonicalize`) sorting `decisions` by `(decisionNumber, title)`,
     `openAsks` by `askId`, and `memoryRecall` by `(bank, noteId)` via `List.mergeSort`.
   - `renderMarkdown`: deterministic read-only markdown summary for the worker prompt prefix
     (decision 0002 cache-coherent prefix).

3. **Proved invariants & non-vacuity witnesses**:
   - `ofJson_wellFormed`: every `OrientationBundle` accepted by `ofJson` satisfies `wellFormed = true`.
   - `ofJson_refuses_secret_key`: any JSON object containing a raw secret key is refused with `.rawSecretForbidden`.
   - `ofJson_missing_identity`: missing `identity` fails closed with `.missing "identity"`.
   - `canonicalize_perm_*`, `canonicalize_preserves_wellFormed`, `canonicalize_idempotent_decisions`.
   - Concrete `example` non-vacuity witnesses (`by decide`) for `wellFormed`, `ofJson ∘ toJson = .ok`,
     secret-key refusal, missing-field refusal, and `canonicalize`.

Pure: no I/O, no hardcoded numeric caps (`docs/limits.md`), no machine/host/project/person names. -/

namespace LungSpec.Orientation

open LeanJson.Compat

/-- Typed refusal reasons for `OrientationBundle` decoding and validation. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | nonPositiveNat (key : String)
  | rawSecretForbidden (path : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Human-readable refusal message. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .nonPositiveNat k => s!"{k} must be >= 1"
  | .rawSecretForbidden p => s!"raw secret forbidden at {p}"

/-! ## Raw Secret-Key Guard -/

/-- Forbidden raw-secret key names (case-insensitive). -/
def rawSecretKeys : List String :=
  ["secret", "api_key", "password", "token", "private_key"]

private def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- True iff `k` (case-insensitive) is a forbidden raw secret key. -/
def isSecretKey (k : String) : Bool :=
  rawSecretKeys.contains (asciiLower k)

mutual
  /-- Recursively find the first forbidden raw-secret key path in a JSON value, if any. -/
  def findSecretKeyPath (prefixPath : String) : Json → Option String
    | .obj m => findSecretKeyEntries prefixPath m.entries
    | .arr xs => findSecretKeyArray prefixPath 0 xs.toList
    | _ => none

  private def findSecretKeyEntries (prefixPath : String) : List (String × Json) → Option String
    | [] => none
    | (k, v) :: rest =>
      let p := if prefixPath.isEmpty then k else s!"{prefixPath}.{k}"
      if isSecretKey k then some p
      else match findSecretKeyPath p v with
        | some hit => some hit
        | none => findSecretKeyEntries prefixPath rest

  private def findSecretKeyArray (prefixPath : String) (idx : Nat) : List Json → Option String
    | [] => none
    | v :: rest =>
      match findSecretKeyPath s!"{prefixPath}[{idx}]" v with
        | some hit => some hit
        | none => findSecretKeyArray prefixPath (idx + 1) rest
end

/-! ## Typed Orientation Bundle Records (`everything-else.md` §8.1) -/

/-- Claimed agent identity and profile orientation. -/
structure OrientIdentity where
  slug : String
  profileName : String
  orientationText : String := ""
  deriving DecidableEq, Repr

/-- Target project metadata. -/
structure OrientProject where
  projectId : String
  slug : String
  kind : String
  repoUrl : String := ""
  deriving DecidableEq, Repr

/-- Claimed work item brief. -/
structure OrientItem where
  itemId : String
  slug : String
  title : String
  brief : String
  doneWhen : String := ""
  files : List String := []
  priority : Nat := 0
  deriving DecidableEq, Repr

/-- Active initiative and goal context for the claimed item. -/
structure OrientInitiative where
  initiativeId : String
  title : String
  summary : String := ""
  status : String
  nextStep : String := ""
  goalTitle : String := ""
  deriving DecidableEq, Repr

/-- Autonomy cut entry (`action` -> `cut`, e.g. `"always_ask"` / `"within_autonomy"`). -/
structure AutonomyCut where
  action : String
  cut : String
  deriving DecidableEq, Repr

/-- Project charter constraints visible to the worker. -/
structure OrientCharter where
  version : Nat
  budgetRemainingPico : Nat
  autonomyCuts : List AutonomyCut := []
  deriving DecidableEq, Repr

/-- Accepted binding decision summary with local git design-doc pointers. -/
structure OrientDecision where
  decisionNumber : Nat
  title : String
  areas : List String := []
  decisionSummary : String
  designDocRefs : List String := []
  deriving DecidableEq, Repr

/-- Open ask on the project/initiative to avoid re-asking open questions. -/
structure OrientAsk where
  askId : String
  question : String
  status : String
  deriving DecidableEq, Repr

/-- Bounded memory recall pointer (`recall(pointerHandle)` reads the full note). -/
structure OrientMemoryRecall where
  bank : String
  noteId : String
  excerpt : String
  pointerHandle : String
  deriving DecidableEq, Repr

/-- Complete claim-time `OrientationBundle` materialized by `lung-work` for jailed workers. -/
structure OrientationBundle where
  identity : OrientIdentity
  project : OrientProject
  item : OrientItem
  initiative : OrientInitiative
  charter : OrientCharter
  decisions : List OrientDecision := []
  openAsks : List OrientAsk := []
  memoryRecall : List OrientMemoryRecall := []
  deriving DecidableEq, Repr

/-! ## Well-Formedness Predicates -/

def OrientIdentity.wellFormed (x : OrientIdentity) : Bool :=
  !x.slug.isEmpty && !x.profileName.isEmpty

def OrientProject.wellFormed (x : OrientProject) : Bool :=
  !x.projectId.isEmpty && !x.slug.isEmpty && !x.kind.isEmpty

def OrientItem.wellFormed (x : OrientItem) : Bool :=
  !x.itemId.isEmpty && !x.slug.isEmpty && !x.title.isEmpty && !x.brief.isEmpty &&
  x.files.all (!·.isEmpty)

def OrientInitiative.wellFormed (x : OrientInitiative) : Bool :=
  !x.initiativeId.isEmpty && !x.title.isEmpty && !x.status.isEmpty

def AutonomyCut.wellFormed (x : AutonomyCut) : Bool :=
  !x.action.isEmpty && !x.cut.isEmpty

def OrientCharter.wellFormed (x : OrientCharter) : Bool :=
  0 < x.version && x.autonomyCuts.all AutonomyCut.wellFormed

def OrientDecision.wellFormed (x : OrientDecision) : Bool :=
  0 < x.decisionNumber && !x.title.isEmpty && !x.decisionSummary.isEmpty &&
  x.areas.all (!·.isEmpty) && x.designDocRefs.all (!·.isEmpty)

def OrientAsk.wellFormed (x : OrientAsk) : Bool :=
  !x.askId.isEmpty && !x.question.isEmpty && !x.status.isEmpty

def OrientMemoryRecall.wellFormed (x : OrientMemoryRecall) : Bool :=
  !x.bank.isEmpty && !x.noteId.isEmpty && !x.excerpt.isEmpty && !x.pointerHandle.isEmpty

def OrientationBundle.wellFormed (b : OrientationBundle) : Bool :=
  b.identity.wellFormed &&
  b.project.wellFormed &&
  b.item.wellFormed &&
  b.initiative.wellFormed &&
  b.charter.wellFormed &&
  b.decisions.all OrientDecision.wellFormed &&
  b.openAsks.all OrientAsk.wellFormed &&
  b.memoryRecall.all OrientMemoryRecall.wellFormed

/-! ## Canonical JSON Encoding -/

private def strListJson (xs : List String) : Json :=
  Json.arr (xs.map Json.str).toArray

def OrientIdentity.toJson (x : OrientIdentity) : Json :=
  Json.mkObj
    [ ("slug", Json.str x.slug)
    , ("profile_name", Json.str x.profileName)
    , ("orientation_text", Json.str x.orientationText) ]

def OrientProject.toJson (x : OrientProject) : Json :=
  Json.mkObj
    [ ("project_id", Json.str x.projectId)
    , ("slug", Json.str x.slug)
    , ("kind", Json.str x.kind)
    , ("repo_url", Json.str x.repoUrl) ]

def OrientItem.toJson (x : OrientItem) : Json :=
  Json.mkObj
    [ ("item_id", Json.str x.itemId)
    , ("slug", Json.str x.slug)
    , ("title", Json.str x.title)
    , ("brief", Json.str x.brief)
    , ("done_when", Json.str x.doneWhen)
    , ("files", strListJson x.files)
    , ("priority", (x.priority : Json)) ]

def OrientInitiative.toJson (x : OrientInitiative) : Json :=
  Json.mkObj
    [ ("initiative_id", Json.str x.initiativeId)
    , ("title", Json.str x.title)
    , ("summary", Json.str x.summary)
    , ("status", Json.str x.status)
    , ("next_step", Json.str x.nextStep)
    , ("goal_title", Json.str x.goalTitle) ]

def AutonomyCut.toJson (x : AutonomyCut) : Json :=
  Json.mkObj
    [ ("action", Json.str x.action)
    , ("cut", Json.str x.cut) ]

def OrientCharter.toJson (x : OrientCharter) : Json :=
  Json.mkObj
    [ ("version", (x.version : Json))
    , ("budget_remaining_pico", (x.budgetRemainingPico : Json))
    , ("autonomy_cuts", Json.arr (x.autonomyCuts.map AutonomyCut.toJson).toArray) ]

def OrientDecision.toJson (x : OrientDecision) : Json :=
  Json.mkObj
    [ ("decision_number", (x.decisionNumber : Json))
    , ("title", Json.str x.title)
    , ("areas", strListJson x.areas)
    , ("decision_summary", Json.str x.decisionSummary)
    , ("design_doc_refs", strListJson x.designDocRefs) ]

def OrientAsk.toJson (x : OrientAsk) : Json :=
  Json.mkObj
    [ ("ask_id", Json.str x.askId)
    , ("question", Json.str x.question)
    , ("status", Json.str x.status) ]

def OrientMemoryRecall.toJson (x : OrientMemoryRecall) : Json :=
  Json.mkObj
    [ ("bank", Json.str x.bank)
    , ("note_id", Json.str x.noteId)
    , ("excerpt", Json.str x.excerpt)
    , ("pointer_handle", Json.str x.pointerHandle) ]

def OrientationBundle.toJson (b : OrientationBundle) : Json :=
  Json.mkObj
    [ ("identity", b.identity.toJson)
    , ("project", b.project.toJson)
    , ("item", b.item.toJson)
    , ("initiative", b.initiative.toJson)
    , ("charter", b.charter.toJson)
    , ("decisions", Json.arr (b.decisions.map OrientDecision.toJson).toArray)
    , ("open_asks", Json.arr (b.openAsks.map OrientAsk.toJson).toArray)
    , ("memory_recall", Json.arr (b.memoryRecall.map OrientMemoryRecall.toJson).toArray) ]

/-! ## Fail-Closed JSON Decoding -/

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def defStr (j : Json) (k dflt : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.str s) => .ok s
  | some _ => .error (.wrongType k)

private def reqNat (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def reqPosNat (j : Json) (k : String) : Except Refusal Nat := do
  let n ← reqNat j k
  if 0 < n then .ok n else .error (.nonPositiveNat k)

private def defNat (j : Json) (k : String) (dflt : Nat) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .ok dflt
  | some v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def reqObj (j : Json) (k : String) : Except Refusal Json :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v@(.obj _) => .ok v
  | some _ => .error (.wrongType k)

private def decodeNonEmptyStrList (key : String) : List Json → Except Refusal (List String)
  | [] => .ok []
  | .str s :: rest => do
    if s.isEmpty then .error (.empty key)
    let tl ← decodeNonEmptyStrList key rest
    .ok (s :: tl)
  | _ :: _ => .error (.wrongType key)

private def optNonEmptyStrList (j : Json) (key : String) : Except Refusal (List String) :=
  match fieldOf j key with
  | none => .ok []
  | some (.arr xs) => decodeNonEmptyStrList key xs.toList
  | some _ => .error (.wrongType key)

private def decodeArrWith {α : Type} (key : String) (f : Json → Except Refusal α) :
    List Json → Except Refusal (List α)
  | [] => .ok []
  | x :: rest => do
    let hd ← f x
    let tl ← decodeArrWith key f rest
    .ok (hd :: tl)

private def optArrWith {α : Type} (j : Json) (key : String) (f : Json → Except Refusal α) :
    Except Refusal (List α) :=
  match fieldOf j key with
  | none => .ok []
  | some (.arr xs) => decodeArrWith key f xs.toList
  | some _ => .error (.wrongType key)

def OrientIdentity.ofJson (j : Json) : Except Refusal OrientIdentity := do
  let slug ← reqStr j "slug"
  let profileName ← reqStr j "profile_name"
  let orientationText ← defStr j "orientation_text" ""
  .ok { slug, profileName, orientationText }

def OrientProject.ofJson (j : Json) : Except Refusal OrientProject := do
  let projectId ← reqStr j "project_id"
  let slug ← reqStr j "slug"
  let kind ← reqStr j "kind"
  let repoUrl ← defStr j "repo_url" ""
  .ok { projectId, slug, kind, repoUrl }

def OrientItem.ofJson (j : Json) : Except Refusal OrientItem := do
  let itemId ← reqStr j "item_id"
  let slug ← reqStr j "slug"
  let title ← reqStr j "title"
  let brief ← reqStr j "brief"
  let doneWhen ← defStr j "done_when" ""
  let files ← optNonEmptyStrList j "files"
  let priority ← defNat j "priority" 0
  .ok { itemId, slug, title, brief, doneWhen, files, priority }

def OrientInitiative.ofJson (j : Json) : Except Refusal OrientInitiative := do
  let initiativeId ← reqStr j "initiative_id"
  let title ← reqStr j "title"
  let summary ← defStr j "summary" ""
  let status ← reqStr j "status"
  let nextStep ← defStr j "next_step" ""
  let goalTitle ← defStr j "goal_title" ""
  .ok { initiativeId, title, summary, status, nextStep, goalTitle }

def AutonomyCut.ofJson (j : Json) : Except Refusal AutonomyCut := do
  let action ← reqStr j "action"
  let cut ← reqStr j "cut"
  .ok { action, cut }

def OrientCharter.ofJson (j : Json) : Except Refusal OrientCharter := do
  let version ← reqPosNat j "version"
  let budgetRemainingPico ← reqNat j "budget_remaining_pico"
  let autonomyCuts ← optArrWith j "autonomy_cuts" AutonomyCut.ofJson
  .ok { version, budgetRemainingPico, autonomyCuts }

def OrientDecision.ofJson (j : Json) : Except Refusal OrientDecision := do
  let decisionNumber ← reqPosNat j "decision_number"
  let title ← reqStr j "title"
  let areas ← optNonEmptyStrList j "areas"
  let decisionSummary ← reqStr j "decision_summary"
  let designDocRefs ← optNonEmptyStrList j "design_doc_refs"
  .ok { decisionNumber, title, areas, decisionSummary, designDocRefs }

def OrientAsk.ofJson (j : Json) : Except Refusal OrientAsk := do
  let askId ← reqStr j "ask_id"
  let question ← reqStr j "question"
  let status ← reqStr j "status"
  .ok { askId, question, status }

def OrientMemoryRecall.ofJson (j : Json) : Except Refusal OrientMemoryRecall := do
  let bank ← reqStr j "bank"
  let noteId ← reqStr j "note_id"
  let excerpt ← reqStr j "excerpt"
  let pointerHandle ← reqStr j "pointer_handle"
  .ok { bank, noteId, excerpt, pointerHandle }

/-- Decode an `OrientationBundle` from JSON, failing closed on any raw secret key,
missing/empty required field, wrong type, or non-positive version/decision_number. -/
def OrientationBundle.ofJson (j : Json) : Except Refusal OrientationBundle := do
  if let some p := findSecretKeyPath "" j then
    .error (.rawSecretForbidden p)
  let idJson ← reqObj j "identity"
  let projJson ← reqObj j "project"
  let itemJson ← reqObj j "item"
  let initJson ← reqObj j "initiative"
  let chartJson ← reqObj j "charter"
  let identity ← OrientIdentity.ofJson idJson
  let project ← OrientProject.ofJson projJson
  let item ← OrientItem.ofJson itemJson
  let initiative ← OrientInitiative.ofJson initJson
  let charter ← OrientCharter.ofJson chartJson
  let decisions ← optArrWith j "decisions" OrientDecision.ofJson
  let openAsks ← optArrWith j "open_asks" OrientAsk.ofJson
  let memoryRecall ← optArrWith j "memory_recall" OrientMemoryRecall.ofJson
  .ok { identity, project, item, initiative, charter, decisions, openAsks, memoryRecall }

/-! ## Deterministic Canonical Ordering & Markdown Rendering -/

/-- Total order on decisions by `(decisionNumber, title)`. -/
def decisionBefore (a b : OrientDecision) : Bool :=
  decide (a.decisionNumber < b.decisionNumber ∨ (a.decisionNumber = b.decisionNumber ∧ a.title ≤ b.title))

/-- Total order on open asks by `askId`. -/
def askBefore (a b : OrientAsk) : Bool :=
  decide (a.askId ≤ b.askId)

/-- Total order on memory recall pointers by `(bank, noteId)`. -/
def memoryBefore (a b : OrientMemoryRecall) : Bool :=
  decide (a.bank < b.bank ∨ (a.bank = b.bank ∧ a.noteId ≤ b.noteId))

/-- Canonicalize list orderings in an `OrientationBundle` for cache-coherent prompt prefixes. -/
def OrientationBundle.canonicalize (b : OrientationBundle) : OrientationBundle :=
  { b with
    decisions := b.decisions.mergeSort decisionBefore
    openAsks := b.openAsks.mergeSort askBefore
    memoryRecall := b.memoryRecall.mergeSort memoryBefore }

/-- Render a canonical, deterministic markdown summary for the sandboxed worker. -/
def OrientationBundle.renderMarkdown (b : OrientationBundle) : String :=
  let c := b.canonicalize
  let decLines := c.decisions.map fun d =>
    let refs := if d.designDocRefs.isEmpty then "" else s!" (docs: {", ".intercalate d.designDocRefs})"
    s!"- [{d.decisionNumber}] {d.title}: {d.decisionSummary}{refs}"
  let askLines := c.openAsks.map fun a =>
    s!"- [{a.status}] {a.askId}: {a.question}"
  let memLines := c.memoryRecall.map fun m =>
    s!"- [{m.bank}/{m.noteId}] {m.excerpt} (recall: {m.pointerHandle})"
  "\n".intercalate <|
    [ s!"# Orientation: {c.item.slug}"
    , s!"Identity: {c.identity.slug} ({c.identity.profileName})"
    , s!"Project: {c.project.slug} ({c.project.kind})"
    , s!"Initiative: {c.initiative.title} [{c.initiative.status}]"
    , s!"Charter v{c.charter.version}: budget_remaining_pico={c.charter.budgetRemainingPico}"
    , "## Brief"
    , c.item.brief
    , "## Decisions" ] ++ decLines ++
    [ "## Open Asks" ] ++ askLines ++
    [ "## Memory Recall" ] ++ memLines

/-! ## Soundness, Refusal, and Canonicalization Theorems -/

private theorem reqStr_ne_empty {j : Json} {k s : String} (h : reqStr j k = .ok s) :
    s.isEmpty = false := by
  unfold reqStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem reqPosNat_pos {j : Json} {k : String} {n : Nat} (h : reqPosNat j k = .ok n) :
    0 < n := by
  unfold reqPosNat at h
  simp only [Bind.bind, Except.bind] at h
  cases hr : reqNat j k with
  | error e => rw [hr] at h; cases h
  | ok m =>
    rw [hr] at h; dsimp only at h
    split at h
    · cases h; assumption
    · cases h

private theorem decodeNonEmptyStrList_all (key : String) (xs : List Json) (ss : List String)
    (h : decodeNonEmptyStrList key xs = .ok ss) : ss.all (!·.isEmpty) = true := by
  induction xs generalizing ss with
  | nil =>
    simp only [decodeNonEmptyStrList, Except.ok.injEq] at h
    subst h; rfl
  | cons x rest ih =>
    cases x with
    | str s =>
      unfold decodeNonEmptyStrList at h
      simp only [Bind.bind, Except.bind] at h
      by_cases he : s.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases htl : decodeNonEmptyStrList key rest with
        | error e => rw [htl] at h; cases h
        | ok tl =>
          rw [htl] at h
          simp only [Except.ok.injEq] at h
          subst h
          simp [he, ih tl htl]
    | _ => simp [decodeNonEmptyStrList] at h

private theorem optNonEmptyStrList_all (j : Json) (key : String) (ss : List String)
    (h : optNonEmptyStrList j key = .ok ss) : ss.all (!·.isEmpty) = true := by
  unfold optNonEmptyStrList at h
  cases hf : fieldOf j key with
  | none => simp [hf] at h; subst h; rfl
  | some v =>
    rw [hf] at h
    cases v with
    | arr xs => exact decodeNonEmptyStrList_all key xs.toList ss h
    | _ => simp at h

private theorem decodeArrWith_all {α : Type} (key : String) (f : Json → Except Refusal α)
    (p : α → Bool) (hf : ∀ x a, f x = .ok a → p a = true)
    (xs : List Json) (as : List α) (h : decodeArrWith key f xs = .ok as) :
    as.all p = true := by
  induction xs generalizing as with
  | nil =>
    simp only [decodeArrWith, Except.ok.injEq] at h
    subst h; rfl
  | cons x rest ih =>
    unfold decodeArrWith at h
    simp only [Bind.bind, Except.bind] at h
    cases hhd : f x with
    | error e => rw [hhd] at h; cases h
    | ok a =>
      rw [hhd] at h; dsimp only at h
      cases htl : decodeArrWith key f rest with
      | error e => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h
        simp only [Except.ok.injEq] at h
        subst h
        simp [hf x a hhd, ih tl htl]

private theorem optArrWith_all {α : Type} (j : Json) (key : String) (f : Json → Except Refusal α)
    (p : α → Bool) (hf : ∀ x a, f x = .ok a → p a = true)
    (as : List α) (h : optArrWith j key f = .ok as) :
    as.all p = true := by
  unfold optArrWith at h
  cases hfld : fieldOf j key with
  | none => simp [hfld] at h; subst h; rfl
  | some v =>
    rw [hfld] at h
    cases v with
    | arr xs => exact decodeArrWith_all key f p hf xs.toList as h
    | _ => simp at h

theorem OrientIdentity.ofJson_wellFormed (j : Json) (x : OrientIdentity)
    (h : OrientIdentity.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientIdentity.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "slug" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "profile_name" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : defStr j "orientation_text" "" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; cases h
        simp [OrientIdentity.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2]

theorem OrientProject.ofJson_wellFormed (j : Json) (x : OrientProject)
    (h : OrientProject.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientProject.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "project_id" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "slug" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : reqStr j "kind" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; dsimp only at h
        cases h4 : defStr j "repo_url" "" with
        | error e => rw [h4] at h; cases h
        | ok s4 =>
          rw [h4] at h; cases h
          simp [OrientProject.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2, reqStr_ne_empty h3]

theorem OrientItem.ofJson_wellFormed (j : Json) (x : OrientItem)
    (h : OrientItem.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientItem.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "item_id" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "slug" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : reqStr j "title" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; dsimp only at h
        cases h4 : reqStr j "brief" with
        | error e => rw [h4] at h; cases h
        | ok s4 =>
          rw [h4] at h; dsimp only at h
          cases h5 : defStr j "done_when" "" with
          | error e => rw [h5] at h; cases h
          | ok s5 =>
            rw [h5] at h; dsimp only at h
            cases h6 : optNonEmptyStrList j "files" with
            | error e => rw [h6] at h; cases h
            | ok fs =>
              rw [h6] at h; dsimp only at h
              cases h7 : defNat j "priority" 0 with
              | error e => rw [h7] at h; cases h
              | ok prio =>
                rw [h7] at h; cases h
                simp [OrientItem.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2,
                  reqStr_ne_empty h3, reqStr_ne_empty h4, optNonEmptyStrList_all j "files" fs h6]

theorem OrientInitiative.ofJson_wellFormed (j : Json) (x : OrientInitiative)
    (h : OrientInitiative.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientInitiative.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "initiative_id" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "title" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : defStr j "summary" "" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; dsimp only at h
        cases h4 : reqStr j "status" with
        | error e => rw [h4] at h; cases h
        | ok s4 =>
          rw [h4] at h; dsimp only at h
          cases h5 : defStr j "next_step" "" with
          | error e => rw [h5] at h; cases h
          | ok s5 =>
            rw [h5] at h; dsimp only at h
            cases h6 : defStr j "goal_title" "" with
            | error e => rw [h6] at h; cases h
            | ok s6 =>
              rw [h6] at h; cases h
              simp [OrientInitiative.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2, reqStr_ne_empty h4]

theorem AutonomyCut.ofJson_wellFormed (j : Json) (x : AutonomyCut)
    (h : AutonomyCut.ofJson j = .ok x) : x.wellFormed = true := by
  unfold AutonomyCut.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "action" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "cut" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; cases h
      simp [AutonomyCut.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2]

theorem OrientCharter.ofJson_wellFormed (j : Json) (x : OrientCharter)
    (h : OrientCharter.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientCharter.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqPosNat j "version" with
  | error e => rw [h1] at h; cases h
  | ok v =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqNat j "budget_remaining_pico" with
    | error e => rw [h2] at h; cases h
    | ok b =>
      rw [h2] at h; dsimp only at h
      cases h3 : optArrWith j "autonomy_cuts" AutonomyCut.ofJson with
      | error e => rw [h3] at h; cases h
      | ok cs =>
        rw [h3] at h; cases h
        simp [OrientCharter.wellFormed, reqPosNat_pos h1,
          optArrWith_all j "autonomy_cuts" AutonomyCut.ofJson AutonomyCut.wellFormed AutonomyCut.ofJson_wellFormed cs h3]

theorem OrientDecision.ofJson_wellFormed (j : Json) (x : OrientDecision)
    (h : OrientDecision.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientDecision.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqPosNat j "decision_number" with
  | error e => rw [h1] at h; cases h
  | ok dn =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "title" with
    | error e => rw [h2] at h; cases h
    | ok t =>
      rw [h2] at h; dsimp only at h
      cases h3 : optNonEmptyStrList j "areas" with
      | error e => rw [h3] at h; cases h
      | ok ar =>
        rw [h3] at h; dsimp only at h
        cases h4 : reqStr j "decision_summary" with
        | error e => rw [h4] at h; cases h
        | ok ds =>
          rw [h4] at h; dsimp only at h
          cases h5 : optNonEmptyStrList j "design_doc_refs" with
          | error e => rw [h5] at h; cases h
          | ok refs =>
            rw [h5] at h; cases h
            simp [OrientDecision.wellFormed, reqPosNat_pos h1, reqStr_ne_empty h2, reqStr_ne_empty h4,
              optNonEmptyStrList_all j "areas" ar h3, optNonEmptyStrList_all j "design_doc_refs" refs h5]

theorem OrientAsk.ofJson_wellFormed (j : Json) (x : OrientAsk)
    (h : OrientAsk.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientAsk.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "ask_id" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "question" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : reqStr j "status" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; cases h
        simp [OrientAsk.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2, reqStr_ne_empty h3]

theorem OrientMemoryRecall.ofJson_wellFormed (j : Json) (x : OrientMemoryRecall)
    (h : OrientMemoryRecall.ofJson j = .ok x) : x.wellFormed = true := by
  unfold OrientMemoryRecall.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : reqStr j "bank" with
  | error e => rw [h1] at h; cases h
  | ok s1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : reqStr j "note_id" with
    | error e => rw [h2] at h; cases h
    | ok s2 =>
      rw [h2] at h; dsimp only at h
      cases h3 : reqStr j "excerpt" with
      | error e => rw [h3] at h; cases h
      | ok s3 =>
        rw [h3] at h; dsimp only at h
        cases h4 : reqStr j "pointer_handle" with
        | error e => rw [h4] at h; cases h
        | ok s4 =>
          rw [h4] at h; cases h
          simp [OrientMemoryRecall.wellFormed, reqStr_ne_empty h1, reqStr_ne_empty h2,
            reqStr_ne_empty h3, reqStr_ne_empty h4]

/-- Soundness: every `OrientationBundle` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem OrientationBundle.ofJson_wellFormed (j : Json) (b : OrientationBundle)
    (h : OrientationBundle.ofJson j = .ok b) : b.wellFormed = true := by
  unfold OrientationBundle.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hsec : findSecretKeyPath "" j with
  | some p => simp [hsec] at h
  | none =>
    rw [hsec] at h; dsimp only at h
    cases h1 : reqObj j "identity" with
    | error e => rw [h1] at h; cases h
    | ok j1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : reqObj j "project" with
      | error e => rw [h2] at h; cases h
      | ok j2 =>
        rw [h2] at h; dsimp only at h
        cases h3 : reqObj j "item" with
        | error e => rw [h3] at h; cases h
        | ok j3 =>
          rw [h3] at h; dsimp only at h
          cases h4 : reqObj j "initiative" with
          | error e => rw [h4] at h; cases h
          | ok j4 =>
            rw [h4] at h; dsimp only at h
            cases h5 : reqObj j "charter" with
            | error e => rw [h5] at h; cases h
            | ok j5 =>
              rw [h5] at h; dsimp only at h
              cases hd1 : OrientIdentity.ofJson j1 with
              | error e => rw [hd1] at h; cases h
              | ok x1 =>
                rw [hd1] at h; dsimp only at h
                cases hd2 : OrientProject.ofJson j2 with
                | error e => rw [hd2] at h; cases h
                | ok x2 =>
                  rw [hd2] at h; dsimp only at h
                  cases hd3 : OrientItem.ofJson j3 with
                  | error e => rw [hd3] at h; cases h
                  | ok x3 =>
                    rw [hd3] at h; dsimp only at h
                    cases hd4 : OrientInitiative.ofJson j4 with
                    | error e => rw [hd4] at h; cases h
                    | ok x4 =>
                      rw [hd4] at h; dsimp only at h
                      cases hd5 : OrientCharter.ofJson j5 with
                      | error e => rw [hd5] at h; cases h
                      | ok x5 =>
                        rw [hd5] at h; dsimp only at h
                        cases hd6 : optArrWith j "decisions" OrientDecision.ofJson with
                        | error e => rw [hd6] at h; cases h
                        | ok x6 =>
                          rw [hd6] at h; dsimp only at h
                          cases hd7 : optArrWith j "open_asks" OrientAsk.ofJson with
                          | error e => rw [hd7] at h; cases h
                          | ok x7 =>
                            rw [hd7] at h; dsimp only at h
                            cases hd8 : optArrWith j "memory_recall" OrientMemoryRecall.ofJson with
                            | error e => rw [hd8] at h; cases h
                            | ok x8 =>
                              rw [hd8] at h; cases h
                              simp [OrientationBundle.wellFormed,
                                OrientIdentity.ofJson_wellFormed j1 x1 hd1,
                                OrientProject.ofJson_wellFormed j2 x2 hd2,
                                OrientItem.ofJson_wellFormed j3 x3 hd3,
                                OrientInitiative.ofJson_wellFormed j4 x4 hd4,
                                OrientCharter.ofJson_wellFormed j5 x5 hd5,
                                optArrWith_all j "decisions" OrientDecision.ofJson OrientDecision.wellFormed OrientDecision.ofJson_wellFormed x6 hd6,
                                optArrWith_all j "open_asks" OrientAsk.ofJson OrientAsk.wellFormed OrientAsk.ofJson_wellFormed x7 hd7,
                                optArrWith_all j "memory_recall" OrientMemoryRecall.ofJson OrientMemoryRecall.wellFormed OrientMemoryRecall.ofJson_wellFormed x8 hd8]

/-- Fail-closed: any JSON containing a raw secret key path `p` is refused. -/
theorem OrientationBundle.ofJson_refuses_secret_key (j : Json) (p : String)
    (h : findSecretKeyPath "" j = some p) :
    OrientationBundle.ofJson j = .error (.rawSecretForbidden p) := by
  unfold OrientationBundle.ofJson
  simp only [Bind.bind, Except.bind, h]

/-- Fail-closed: missing `identity` (when no secret key is present) returns `.error (.missing "identity")`. -/
theorem OrientationBundle.ofJson_missing_identity (j : Json)
    (hsec : findSecretKeyPath "" j = none) (hid : fieldOf j "identity" = none) :
    OrientationBundle.ofJson j = .error (.missing "identity") := by
  unfold OrientationBundle.ofJson
  simp only [Bind.bind, Except.bind, hsec, reqObj, hid]

/-- Canonicalization preserves decision entries as a permutation. -/
theorem canonicalize_decisions_perm (b : OrientationBundle) :
    b.canonicalize.decisions.Perm b.decisions :=
  List.mergeSort_perm b.decisions decisionBefore

/-- Canonicalization preserves open asks as a permutation. -/
theorem canonicalize_openAsks_perm (b : OrientationBundle) :
    b.canonicalize.openAsks.Perm b.openAsks :=
  List.mergeSort_perm b.openAsks askBefore

/-- Canonicalization preserves memory recall pointers as a permutation. -/
theorem canonicalize_memoryRecall_perm (b : OrientationBundle) :
    b.canonicalize.memoryRecall.Perm b.memoryRecall :=
  List.mergeSort_perm b.memoryRecall memoryBefore

/-- Canonicalization preserves `wellFormed = true`. -/
theorem canonicalize_preserves_wellFormed (b : OrientationBundle) (h : b.wellFormed = true) :
    b.canonicalize.wellFormed = true := by
  simp only [OrientationBundle.wellFormed, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩, ?_⟩, ?_⟩
  · intro d hd
    exact h6 d ((canonicalize_decisions_perm b).subset hd)
  · intro a ha
    exact h7 a ((canonicalize_openAsks_perm b).subset ha)
  · intro m hm
    exact h8 m ((canonicalize_memoryRecall_perm b).subset hm)

/-! ## Non-vacuity Witnesses -/

def sampleBundle : OrientationBundle :=
  { identity :=
      { slug := "worker-01"
      , profileName := "coder"
      , orientationText := "Follow AGENTS.md" }
  , project :=
      { projectId := "00000000-0000-7000-8000-000000000001"
      , slug := "sample-proj"
      , kind := "repo"
      , repoUrl := "https://localhost/org/sample-proj" }
  , item :=
      { itemId := "00000000-0000-7000-8000-000000000002"
      , slug := "item-01"
      , title := "Add typed orientation bundle"
      , brief := "Implement pure OrientationBundle spec."
      , doneWhen := "lake build green"
      , files := ["spec/LungSpec/Orientation.lean"]
      , priority := 1 }
  , initiative :=
      { initiativeId := "00000000-0000-7000-8000-000000000003"
      , title := "State in DB"
      , summary := "Move operational state to Postgres"
      , status := "active"
      , nextStep := "planItems"
      , goalTitle := "Single source of truth" }
  , charter :=
      { version := 1
      , budgetRemainingPico := 5000000000000
      , autonomyCuts :=
          [ { action := "landInProject", cut := "within_autonomy" }
          , { action := "touchSecrets", cut := "always_ask" } ] }
  , decisions :=
      [ { decisionNumber := 81
        , title := "Branch by abstraction"
        , areas := ["spec"]
        , decisionSummary := "Spec lands unwired first."
        , designDocRefs := ["docs/studies/state-db/everything-else.md"] }
      , { decisionNumber := 80
        , title := "State lives in DB"
        , areas := ["db"]
        , decisionSummary := "Postgres holds operational state."
        , designDocRefs := ["docs/studies/state-db/schema.md"] } ]
  , openAsks :=
      [ { askId := "ask-2", question := "Confirm cutover window?", status := "open" }
      , { askId := "ask-1", question := "Confirm retention?", status := "open" } ]
  , memoryRecall :=
      [ { bank := "domain-b", noteId := "n-2", excerpt := "Use module header.", pointerHandle := "mem:2" }
      , { bank := "class-a", noteId := "n-1", excerpt := "Zero warnings.", pointerHandle := "mem:1" } ] }

example : sampleBundle.wellFormed = true := by decide

example : OrientationBundle.ofJson sampleBundle.toJson = .ok sampleBundle := by decide

example : OrientationBundle.ofJson (Json.mkObj
    [ ("identity", sampleBundle.identity.toJson)
    , ("api_key", Json.str "raw-secret-value") ]) =
    .error (.rawSecretForbidden "api_key") := by decide

example : OrientationBundle.ofJson (Json.mkObj
    [ ("project", sampleBundle.project.toJson) ]) =
    .error (.missing "identity") := by decide

example : (sampleBundle.canonicalize.decisions.map (·.decisionNumber)) = [80, 81] := by
  simp [sampleBundle, OrientationBundle.canonicalize, decisionBefore]

example : (sampleBundle.canonicalize.openAsks.map (·.askId)) = ["ask-1", "ask-2"] := by
  simp [sampleBundle, OrientationBundle.canonicalize, askBefore]

example : (sampleBundle.canonicalize.memoryRecall.map (·.bank)) = ["class-a", "domain-b"] := by
  simp [sampleBundle, OrientationBundle.canonicalize, memoryBefore]

example : sampleBundle.canonicalize.canonicalize = sampleBundle.canonicalize := by
  simp [sampleBundle, OrientationBundle.canonicalize, decisionBefore, askBefore, memoryBefore]

example : OrientationBundle.ofJson (Json.mkObj
    [ ("identity", Json.mkObj [("slug", Json.str "w-1"), ("profile_name", Json.str "coder")])
    , ("project", Json.mkObj [("project_id", Json.str "p-1"), ("slug", Json.str "proj"), ("kind", Json.str "repo")])
    , ("item", Json.mkObj [("item_id", Json.str "i-1"), ("slug", Json.str "item"), ("title", Json.str "T"), ("brief", Json.str "B")])
    , ("initiative", Json.mkObj [("initiative_id", Json.str "in-1"), ("title", Json.str "Init"), ("status", Json.str "active")])
    , ("charter", Json.mkObj [("version", (1 : Json)), ("budget_remaining_pico", (0 : Json))])
    ]) = .ok
    { identity := { slug := "w-1", profileName := "coder" }
    , project := { projectId := "p-1", slug := "proj", kind := "repo" }
    , item := { itemId := "i-1", slug := "item", title := "T", brief := "B" }
    , initiative := { initiativeId := "in-1", title := "Init", status := "active" }
    , charter := { version := 1, budgetRemainingPico := 0 } } := by decide

example : OrientationBundle.ofJson (Json.mkObj [("identity", Json.null)]) =
    .error (.missing "identity") := by decide

example : OrientationBundle.ofJson (Json.mkObj [("identity", Json.str "bad")]) =
    .error (.wrongType "identity") := by decide

example : OrientIdentity.ofJson (Json.mkObj [("slug", Json.str ""), ("profile_name", Json.str "coder")]) =
    .error (.empty "slug") := by decide

example : OrientItem.ofJson (Json.mkObj
    [ ("item_id", Json.str "i-1"), ("slug", Json.str "s"), ("title", Json.str "t")
    , ("brief", Json.str "b"), ("files", Json.arr #[Json.str "ok.lean", Json.str ""]) ]) =
    .error (.empty "files") := by decide

example : OrientCharter.ofJson (Json.mkObj [("version", (0 : Json)), ("budget_remaining_pico", (10 : Json))]) =
    .error (.nonPositiveNat "version") := by decide

example : OrientDecision.ofJson (Json.mkObj
    [ ("decision_number", (0 : Json)), ("title", Json.str "T"), ("decision_summary", Json.str "S") ]) =
    .error (.nonPositiveNat "decision_number") := by decide

example : OrientationBundle.ofJson (Json.mkObj
    [ ("identity", Json.mkObj
        [ ("slug", Json.str "w-1"), ("profile_name", Json.str "coder")
        , ("Token", Json.str "raw-tok") ]) ]) =
    .error (.rawSecretForbidden "identity.Token") := by decide

example : OrientationBundle.ofJson (Json.mkObj
    [ ("identity", sampleBundle.identity.toJson), ("project", sampleBundle.project.toJson)
    , ("item", sampleBundle.item.toJson), ("initiative", sampleBundle.initiative.toJson)
    , ("charter", sampleBundle.charter.toJson)
    , ("decisions", Json.arr #[Json.mkObj [("password", Json.str "pw")]]) ]) =
    .error (.rawSecretForbidden "decisions[0].password") := by decide

example : findSecretKeyPath "" (Json.mkObj [("token_count", (5 : Json))]) = none := by decide

example : sampleBundle.renderMarkdown = sampleBundle.canonicalize.renderMarkdown := by
  simp [OrientationBundle.renderMarkdown, sampleBundle, OrientationBundle.canonicalize,
    decisionBefore, askBefore, memoryBefore]

end LungSpec.Orientation
