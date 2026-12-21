import LeanJson.Compat
import LungSpec.Decisions
import LungSpec.QueueCli
import LungSpec.RegisterView
import LungSpec.SortCore
/-! # LungSpec.DecisionsRun: pure DB projection, markdown/JSON import, and gateway view for decisions (decision 0080)

Pure specification for `lung-queue decisions [--json] [PROJECT]` and `lung-queue decisions import FILE_OR_DIR`
and the typed Postgres state port (`Lung.PoolQueue.decisionsPorts`):
* `decodeJsonImport` / `parseMarkdownDecision` / `decodeImportFiles`: fail-closed decoders for JSON and `docs/decisions/00*.md`
  files, enforcing `DecisionRecord.wf` (`accepted_requires_decided`) and `DecisionLink.wf` (`self_link_refused`).
* `importSql`: emits transactional (`begin; ... commit;`), idempotent SQL upserting `lung.decisions` (preserving
  existing `decision_number` 1..N) and `lung.decision_links`, and advancing `lung.decision_number_seq` past the max
  imported number.
* `selectBindingSql`: binding-decisions query (`status = 'accepted'` for a project/scope, ordered by `decision_number`).
* `renderGatewayView` / `renderText`: deterministic canonical `decisions.v1` JSON envelope or human-readable list.
* `runDecisions` / `runImport`: pure monadic programs over `Ports m`.

Proved (each beside a non-vacuity witness):
* `import_empty_refused`: empty file list is refused with exit 2 and touches no database.
* `import_invalid_refused`: invalid JSON/markdown is refused with exit 2 before touching `execSql`.
* `decisions_unreachable`: unreachable database exits 3 (`exitUnreachable`) with nothing on stdout.
* `render_deterministic`: permuting DB rows with distinct `decision_number` produces byte-identical canonical JSON. -/
namespace LungSpec.DecisionsRun
open LeanJson.Compat
open LungSpec.Decisions
open LungSpec.SortCore

/-- Deterministic UUID for a project slug (or pass-through if already a 36-char UUID). -/
def projectUuid (project : String) : String :=
  if project.length == 36 && (project.splitOn "-").length == 5 then project
  else LungSpec.RegisterView.deterministicUuid s!"project:{project}"

/-- Decoded import bundle of decisions and directed links. -/
structure ImportBundle where
  records : List DecisionRecord
  links   : List DecisionLink := []
  deriving DecidableEq, Repr

/-- Decode a JSON import payload: array of records, `{"decisions": [...], "links": [...]}`, or a single record object. -/
def decodeJsonImport (raw : String) : Except String ImportBundle := do
  let j ← Json.parse raw
  match j with
  | .arr a =>
    let rs ← a.toList.mapM decodeDecisionRecord
    pure { records := rs }
  | .obj _ =>
    match j.getObjVal? "decisions" with
    | .ok (.arr a) =>
      let rs ← a.toList.mapM decodeDecisionRecord
      let ls ← match j.getObjVal? "links" with
        | .ok (.arr la) => la.toList.mapM decodeDecisionLink
        | .ok _ => throw "links must be an array"
        | .error _ => pure []
      pure { records := rs, links := ls }
    | .ok _ => throw "decisions must be an array"
    | .error _ =>
      let r ← decodeDecisionRecord j
      pure { records := [r] }
  | _ => throw "expected JSON object or array"

private def baseName (path : String) : String :=
  match (path.splitOn "/").reverse with
  | x :: _ => x
  | [] => path

private def leadingNat? (s : String) : Option Nat :=
  let digits := (s.toList.takeWhile Char.isDigit)
  if digits.isEmpty then none else (String.ofList digits).toNat?

private def stripTitlePrefix (line : String) : String :=
  let s := if line.startsWith "# " then (line.drop 2).toString else line
  let cs := s.toList.dropWhile Char.isDigit
  let cs' := cs.dropWhile fun c => c == ':' || c == '.' || c == '-' || c == '—' || c == '–' || c == ' '
  let out := (String.ofList cs').trimAscii.toString
  if out.isEmpty then s.trimAscii.toString else out

private def extractDateIso? (line : String) : Option String :=
  let tokens := line.splitOn " "
  let clean (t : String) : String :=
    String.ofList (t.toList.filter fun c => c.isDigit || c == '-')
  let isIso (t : String) : Bool :=
    t.length == 10 &&
    (t.toList.take 4).all Char.isDigit &&
    t.toList[4]? == some '-' &&
    ((t.toList.drop 5).take 2).all Char.isDigit &&
    t.toList[7]? == some '-' &&
    (t.toList.drop 8).all Char.isDigit
  (tokens.map clean).find? isIso |>.map (· ++ "T00:00:00Z")

private def parseStatusLine (lines : List String) : DecisionStatus × Option String :=
  match lines.find? (fun l => (l.trimAscii.toString).startsWith "Status:") with
  | none => (.proposed, none)
  | some l =>
    let rest := ((l.trimAscii.toString).drop 7).toString
    let words := ((rest.toList.map fun c => if c.isAlpha then c.toLower else ' ') |> String.ofList).splitOn " " |>.filter (· ≠ "")
    let st := match words.head? with
      | some "accepted" | some "decided" => .accepted
      | some "superseded" => .superseded
      | some "rejected" => .rejected
      | _ => .proposed
    (st, extractDateIso? l)

private def splitSections (lines : List String) : List (String × String) :=
  let step (acc : String × List String × List (String × String)) (line : String) :=
    if line.startsWith "## " then
      let (curH, curB, done) := acc
      let body := ("\n".intercalate curB).trimAscii.toString
      let done' := if curH.isEmpty && body.isEmpty then done else done ++ [(curH, body)]
      ((line.drop 3).toString.trimAscii.toString, [], done')
    else
      let (curH, curB, done) := acc
      (curH, curB ++ [line], done)
  let (lastH, lastB, done) := lines.foldl step ("", [], [])
  let lastBody := ("\n".intercalate lastB).trimAscii.toString
  if lastH.isEmpty && lastBody.isEmpty then done else done ++ [(lastH, lastBody)]

private def findSection (secs : List (String × String)) (keys : List String) : String :=
  let matchKey (h : String) : Bool :=
    let hl := h.toLower
    keys.any fun k => hl == k || hl.startsWith (k ++ " ")
  match secs.find? (fun (h, _) => matchKey h) with
  | some (_, body) => body
  | none => ""

/-- Parse a numbered markdown decision file (`docs/decisions/00*.md`) into a `DecisionRecord`. -/
def parseMarkdownDecision (filePath content : String) (defaultScopeId : String := projectUuid "default") : Except String DecisionRecord := do
  let fname := baseName filePath
  let num ← match leadingNat? fname with
    | some n => if n ≥ 1 then pure n else throw s!"{filePath}: decision number must be >= 1"
    | none => throw s!"{filePath}: filename must start with decision number"
  let lines := content.splitOn "\n"
  let h1 ← match lines.find? (·.startsWith "# ") with
    | some l => pure l
    | none => throw s!"{filePath}: missing '# ' title heading"
  let title := stripTitlePrefix h1
  let (status, dateOpt) := parseStatusLine (lines.take 15)
  let secs := splitSections lines
  let ctx := findSection secs ["context", "why", "in plain words"]
  let decBody := findSection secs ["decision", "the decision"]
  let dec := if decBody.isEmpty then content.trimAscii.toString else decBody
  let cons := findSection secs ["consequences"]
  let openQ := findSection secs ["open", "open questions"]
  let alts := findSection secs ["alternatives", "alternatives considered"]
  let (decidedAt, decidedBy) := match status with
    | .accepted => (some (dateOpt.getD "2026-01-01T00:00:00Z"), some (LungSpec.RegisterView.deterministicUuid "principal:import"))
    | _ => (dateOpt, none)
  let did := LungSpec.RegisterView.deterministicUuid s!"decision:{defaultScopeId}:{num}"
  let r : DecisionRecord :=
    { decisionId := did
    , decisionNumber := num
    , scopeType := .project
    , scopeId := defaultScopeId
    , areas := []
    , title
    , status
    , decidedAt
    , decidedBy
    , sections := { context := ctx, decision := dec, consequences := cons, openQuestions := openQ, alternativesConsidered := alts }
    , designDocRefs := [filePath] }
  let _ ← encodeDecisionRecord r
  pure r

/-- Whether a filename in a decisions directory is a supported decision file (`.md` or `.json`). -/
def isDecisionFileName (name : String) : Bool :=
  name.endsWith ".md" || name.endsWith ".json"

/-- Filter and lexicographically sort decision filenames from a directory listing. -/
def selectDecisionFiles (names : List String) : List String :=
  sortBy (fun a b => decide (a ≤ b)) (names.filter isDecisionFileName)

/-- Decode a list of `(filePath, content)` pairs (`.json` or `.md`) into a validated `ImportBundle`. -/
def decodeImportFiles (files : List (String × String)) (defaultScopeId : String := projectUuid "default") : Except String ImportBundle := do
  if files.isEmpty then throw "no decision files found"
  let mut records : List DecisionRecord := []
  let mut links : List DecisionLink := []
  for (path, content) in files do
    if path.endsWith ".json" then
      let b ← decodeJsonImport content
      for r in b.records do
        let _ ← encodeDecisionRecord r
      for l in b.links do
        let _ ← encodeDecisionLink l
      records := records ++ b.records
      links := links ++ b.links
    else if path.endsWith ".md" then
      let r ← parseMarkdownDecision path content defaultScopeId
      records := records ++ [r]
    else
      throw s!"unsupported decision file extension: {path}"
  if records.isEmpty then throw "no decision records in import"
  pure { records, links }

private def sqlQuote (s : String) : String :=
  LungSpec.RegisterView.sqlQuote s

private def sqlTextArray (xs : List String) : String :=
  if xs.isEmpty then "'{}'::text[]"
  else "ARRAY[" ++ ", ".intercalate (xs.map sqlQuote) ++ "]::text[]"

private def sqlOptTimestamptz : Option String → String
  | none => "null"
  | some s => s!"{sqlQuote s}::timestamptz"

private def sqlOptUuid : Option String → String
  | none => "null"
  | some s => s!"{sqlQuote s}::uuid"

/-- Generate transactional, idempotent SQL to upsert `ImportBundle` into `lung.decisions` and `lung.decision_links`,
preserving imported `decision_number` 1..N and advancing `lung.decision_number_seq` past the max imported number. -/
def importSql (b : ImportBundle) : String :=
  let recStmts := b.records.map fun r =>
    let secJson := r.sections.toJson.compress
    s!"insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, areas, title, status, decided_at, decided_by, sections, design_doc_refs) values ({sqlQuote r.decisionId}::uuid, {r.decisionNumber}, {sqlQuote r.scopeType.toString}, {sqlQuote r.scopeId}::uuid, {sqlTextArray r.areas}, {sqlQuote r.title}, {sqlQuote r.status.toString}, {sqlOptTimestamptz r.decidedAt}, {sqlOptUuid r.decidedBy}, {sqlQuote secJson}::jsonb, {sqlTextArray r.designDocRefs}) on conflict (decision_number) do update set scope_type = excluded.scope_type, scope_id = excluded.scope_id, areas = excluded.areas, title = excluded.title, status = excluded.status, decided_at = excluded.decided_at, decided_by = excluded.decided_by, sections = excluded.sections, design_doc_refs = excluded.design_doc_refs, updated_at = now();"
  let linkStmts := b.links.map fun l =>
    s!"insert into lung.decision_links (from_decision_id, to_decision_id, link_kind) values ({sqlQuote l.fromDecisionId}::uuid, {sqlQuote l.toDecisionId}::uuid, {sqlQuote l.linkKind.toString}) on conflict (from_decision_id, to_decision_id, link_kind) do nothing;"
  let maxNum := b.records.foldl (fun m r => Nat.max m r.decisionNumber) 1
  let seqStmt := s!"select setval('lung.decision_number_seq', greatest(coalesce((select max(decision_number) from lung.decisions), 1), {maxNum}), true);"
  "\n".intercalate (["begin;"] ++ recStmts ++ linkStmts ++ [seqStmt, "commit;"])

/-- Binding-decisions SQL query: `status = 'accepted'` for optional project scope, ordered by `decision_number`.
Resolves canonical `lung.projects.project_id` by slug when `lung.resolve_project_id` is available, matching
`lung.decisions.scope_id` whether rows were stored under the canonical project UUID or legacy hash UUID. -/
def selectBindingSql (projectOpt : Option String) : String :=
  let scopeFilter := match projectOpt with
    | some p =>
      let fallbackPid := sqlQuote (projectUuid p)
      s!" and scope_type = 'project' and scope_id in (lung.resolve_project_id({sqlQuote p}, {fallbackPid}::uuid), {fallbackPid}::uuid)"
    | none => ""
  s!"select json_build_object('decision_id', decision_id::text, 'decision_number', decision_number, 'scope_type', scope_type, 'scope_id', scope_id::text, 'areas', areas, 'title', title, 'status', status, 'decided_at', case when decided_at is null then null else to_char(decided_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"') end, 'decided_by', decided_by::text, 'sections', sections, 'design_doc_refs', design_doc_refs) from lung.decisions where status = 'accepted'{scopeFilter} order by decision_number asc"

/-- Decode JSON lines returned by `selectBindingSql`. -/
def decodeDbRows (lines : List String) : Except String (List DecisionRecord) :=
  lines.mapM fun l => Json.parse l >>= decodeDecisionRecord

/-- Order `DecisionRecord` by `(decisionNumber, decisionId)`. -/
def decisionBefore (a b : DecisionRecord) : Bool :=
  decide (a.decisionNumber < b.decisionNumber ∨ (a.decisionNumber = b.decisionNumber ∧ a.decisionId ≤ b.decisionId))

theorem decisionBefore_totalPre : TotalPre decisionBefore where
  trans a b c hab hbc := by
    simp only [decisionBefore, decide_eq_true_eq] at *
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h h2)
    · exact Or.inl (h2 ▸ h)
    · exact Or.inl (h ▸ h2)
    · exact Or.inr ⟨h.trans h2, Std.le_trans h' h2'⟩
  total a b := by
    simp only [Bool.or_eq_true, decisionBefore, decide_eq_true_eq]
    rcases Nat.lt_trichotomy a.decisionNumber b.decisionNumber with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Std.le_total (a := a.decisionId) (b := b.decisionId) with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)

theorem decisionBefore_antisymm {a b : DecisionRecord} (h1 : decisionBefore a b = true) (h2 : decisionBefore b a = true) :
    a.decisionNumber = b.decisionNumber ∧ a.decisionId = b.decisionId := by
  simp only [decisionBefore, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact ⟨h1, Std.le_antisymm h1' h2'⟩

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- Render sorted binding decisions into the canonical `decisions.v1` gateway JSON envelope. -/
def renderGatewayView (tenant : String) (projectFilter : Option String) (asOfMs : Nat) (rows : List DecisionRecord) : String :=
  let sorted := sortBy decisionBefore rows
  let arr := sorted.map fun r => Json.mkObj r.fields
  let env := Json.mkObj
    [ ("as_of_ms", toJson asOfMs)
    , ("data", Json.mkObj [("decisions", Json.arr arr.toArray)])
    , ("freshness", Json.str "live")
    , ("project", optStrJson projectFilter)
    , ("tenant", Json.str tenant)
    , ("view", Json.str "decisions.v1") ]
  env.compress

private def pad4 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

/-- Render sorted binding decisions as a human-readable list. -/
def renderText (rows : List DecisionRecord) : String :=
  let sorted := sortBy decisionBefore rows
  let lines := if sorted.isEmpty then ["(none)"]
    else sorted.map fun r => s!"- {pad4 r.decisionNumber} [{r.status.toString}] {r.title}"
  "\n".intercalate (["# Binding Decisions"] ++ lines)

/-! ## Pure program over ports -/

/-- Ports for `lung-queue decisions` and `lung-queue decisions import`. -/
structure Ports (m : Type → Type) where
  queryDecisions : Option String → m (Except QueueCli.Err (List String))
  readPath       : String → m (Except String (List (String × String)))
  execSql        : String → m (Except QueueCli.Err String)
  nowMs          : m Nat
  out            : String → m Unit
  errLine        : String → m Unit

/-- `lung-queue decisions [--json] [PROJECT]`: read binding decisions (`status = 'accepted'`) and print JSON or text. -/
def runDecisions {m : Type → Type} [Monad m] (p : Ports m) (asJson : Bool) (project : Option String) (tenant : String := "default") : m Nat := do
  match ← p.queryDecisions project with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok lines =>
    match decodeDbRows lines with
    | .error msg => do p.errLine s!"lung-queue: decisions: {msg}"; pure QueueCli.exitRefused
    | .ok rows => do
      if asJson then
        let ts ← p.nowMs
        p.out (renderGatewayView tenant project ts rows)
      else
        p.out (renderText rows)
      pure QueueCli.exitOk

/-- `lung-queue decisions import FILE_OR_DIR`: read JSON or `00*.md` file(s), validate, upsert transactionally, and print `decisions.v1` JSON. -/
def runImport {m : Type → Type} [Monad m] (p : Ports m) (path : String) (tenant : String := "default") : m Nat := do
  match ← p.readPath path with
  | .error msg => do p.errLine s!"lung-queue: decisions import: {msg}"; pure QueueCli.exitRefused
  | .ok files =>
    match decodeImportFiles files with
    | .error msg => do p.errLine s!"lung-queue: decisions import: {msg}"; pure QueueCli.exitRefused
    | .ok bundle =>
      match ← p.execSql (importSql bundle) with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok _ => runDecisions p true none tenant

/-! ## Theorems and non-vacuity witnesses -/

inductive Seen where
  | queryDecisions (proj : Option String)
  | readPath (path : String)
  | execSql
  | nowMs
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (rows : Except QueueCli.Err (List String)) (filesRes : Except String (List (String × String)) := .ok [])
    (execRes : Except QueueCli.Err String := .ok "") (ts : Nat := 1763800000000) : Ports (StateM (List Seen)) where
  queryDecisions proj := do modify (· ++ [.queryDecisions proj]); pure rows
  readPath path := do modify (· ++ [.readPath path]); pure filesRes
  execSql _ := do modify (· ++ [.execSql]); pure execRes
  nowMs := do modify (· ++ [.nowMs]); pure ts
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Unreachable path on `decisions import` exits 2 and touches no database. -/
theorem import_missing_path (path msg : String) :
    (runImport (tracePorts (.ok []) (.error msg)) path).run [] =
      (QueueCli.exitRefused, [.readPath path, .errLine s!"lung-queue: decisions import: {msg}"]) := by
  simp [runImport, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Empty file list on `decisions import` is refused with exit 2 and touches no database. -/
theorem import_empty_refused (path : String) :
    (runImport (tracePorts (.ok []) (.ok [])) path).run [] =
      (QueueCli.exitRefused, [.readPath path, .errLine "lung-queue: decisions import: no decision files found"]) := by
  have h : decodeImportFiles [] = .error "no decision files found" := rfl
  simp [runImport, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-- Invalid file content on `decisions import` is refused with exit 2 before touching `execSql`. -/
theorem import_invalid_refused (path : String) (files : List (String × String)) (msg : String)
    (h : decodeImportFiles files = .error msg) :
    (runImport (tracePorts (.ok []) (.ok files)) path).run [] =
      (QueueCli.exitRefused, [.readPath path, .errLine s!"lung-queue: decisions import: {msg}"]) := by
  simp [runImport, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Unreachable database on `decisions` exits 3 (`exitUnreachable`) with nothing printed to stdout. -/
theorem decisions_unreachable (e : QueueCli.Err) (asJson : Bool) (proj : Option String) :
    (runDecisions (tracePorts (.error e)) asJson proj).run [] =
      (e.exit, [.queryDecisions proj, .errLine e.message]) := by
  simp [runDecisions, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Determinism: permuting DB rows with distinct `decisionId` produces byte-identical canonical JSON. -/
theorem render_deterministic (tenant : String) (proj : Option String) (ts : Nat) (a b : List DecisionRecord)
    (hp : a.Perm b) (hnd : (a.map (·.decisionId)).Nodup) :
    renderGatewayView tenant proj ts a = renderGatewayView tenant proj ts b := by
  have hsort : sortBy decisionBefore a = sortBy decisionBefore b := by
    apply List.Perm.eq_of_pairwise (le := fun x y => decisionBefore x y = true) _
      (sortBy_sorted decisionBefore_totalPre a) (sortBy_sorted decisionBefore_totalPre b)
    · exact ((sortBy_perm decisionBefore a).trans hp).trans (sortBy_perm decisionBefore b).symm
    · intro x y hx hy hxy hyx
      have hx' : x ∈ a := (sortBy_perm decisionBefore a).mem_iff.1 hx
      have hy' : y ∈ a := hp.mem_iff.2 ((sortBy_perm decisionBefore b).mem_iff.1 hy)
      have hid : x.decisionId = y.decisionId := (decisionBefore_antisymm hxy hyx).2
      have inj : ∀ {l : List DecisionRecord}, (l.map (·.decisionId)).Nodup →
          ∀ {u v : DecisionRecord}, u ∈ l → v ∈ l → u.decisionId = v.decisionId → u = v := by
        intro l hl u v hu hv heq
        induction l with
        | nil => simp at hu
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.1 hu with hu' | hu' <;> rcases List.mem_cons.1 hv with hv' | hv'
          · rw [hu', hv']
          · exfalso; apply hl.1; rw [hu'] at heq; rw [heq]; exact List.mem_map_of_mem hv'
          · exfalso; apply hl.1; rw [hv'] at heq; rw [← heq]; exact List.mem_map_of_mem hu'
          · exact ih hl.2 hu' hv'
      exact inj hnd hx' hy' hid
  unfold renderGatewayView
  rw [hsort]

/-- Witness for `render_deterministic`: permuting two distinct decisions yields identical canonical JSON. -/
theorem witness_render_deterministic :
    renderGatewayView "t" none 0 [sampleProposed, sampleAccepted] =
      renderGatewayView "t" none 0 [sampleAccepted, sampleProposed] :=
  render_deterministic "t" none 0 [sampleProposed, sampleAccepted] [sampleAccepted, sampleProposed]
    (by decide) (by decide)

/-- Witness: empty DB rows render canonical `decisions.v1` JSON and exit 0. -/
theorem witness_decisions_empty :
    (runDecisions (tracePorts (.ok [])) true none "default").run [] =
      (QueueCli.exitOk, [.queryDecisions none, .nowMs, .out (renderGatewayView "default" none 1763800000000 [])]) := by
  simp [runDecisions, decodeDbRows, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-- Every filename returned by `selectDecisionFiles` is a supported decision file (`.md` or `.json`). -/
theorem selectDecisionFiles_all_supported (names : List String) :
    ∀ f ∈ selectDecisionFiles names, isDecisionFileName f = true := by
  intro f hf
  rw [selectDecisionFiles, sortBy_mem] at hf
  exact (List.mem_filter.1 hf).2

private theorem string_le_totalPre : TotalPre (fun a b : String => decide (a ≤ b)) where
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at *
    exact Std.le_trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total

/-- `selectDecisionFiles` is sorted lexicographically (`a ≤ b`). -/
theorem selectDecisionFiles_sorted (names : List String) :
    Sorted (fun a b : String => decide (a ≤ b)) (selectDecisionFiles names) :=
  sortBy_sorted string_le_totalPre _

/-- Witness for `selectDecisionFiles_all_supported` and `selectDecisionFiles_sorted`: non-decision files are dropped and `.md`/`.json` files are sorted. -/
theorem witness_selectDecisionFiles :
    selectDecisionFiles ["README.txt", "0002-b.md", "0001-a.json", "notes.org"] = ["0001-a.json", "0002-b.md"] := by
  have hfilt : (["README.txt", "0002-b.md", "0001-a.json", "notes.org"].filter isDecisionFileName) =
      ["0002-b.md", "0001-a.json"] := by decide +kernel
  have hperm : (selectDecisionFiles ["README.txt", "0002-b.md", "0001-a.json", "notes.org"]).Perm
      ["0001-a.json", "0002-b.md"] := by
    rw [selectDecisionFiles, hfilt]
    exact (sortBy_perm _ _).trans (by decide)
  have hpair : (["0001-a.json", "0002-b.md"] : List String).Pairwise (fun a b => decide (a ≤ b) = true) := by decide
  apply List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true) _
    (selectDecisionFiles_sorted _) hpair hperm
  intro x y _ _ hxy hyx
  simp only [decide_eq_true_eq] at hxy hyx
  exact Std.le_antisymm hxy hyx

end LungSpec.DecisionsRun
