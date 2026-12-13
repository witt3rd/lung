module

public import Std.Time.Date.PlainDate

/-! # LungSpec.MemoryNote: typed memory notes, evidence resolution, and canonical stored form

incubating: candidate vbm-memory-judge

Pure specification for `I-12` (slice 11, decision `0076`):
- `EvidenceRef` and `Evidence`: typed provenance pointers into `Facts` (`SessionFacts` view);
  every `Note` carries a non-empty evidence list (`evidence_ne_nil`).
- `Kind`: `fact | observation | preference` (refining `Procedure` / `Rule` out of memory).
- `Target`: `cls | domain | identity` (the reflector's proposed bank; routing is the judge's).
- `Decay`: `durable | untilDate Std.Time.PlainDate | state` (`state` is never storable: `state_not_storable`).
- Admission fields: non-empty `appliesWhen`, `targetRole`, and `doDifferently` alongside `statement`.
- `Note.ofRaw?`: fail-closed smart constructor requiring non-empty admission fields and every
  evidence pointer to resolve in `Facts` (`ofRaw_none_of_unresolved`, `ofRaw_some_resolves`).
- `Note.render` / `Note.decode`: canonical stored form whose first line is the provenance header
  (`note of run <id>, kind <k>, bank <b>, evidence <e>, decays <d>`), with round-trip
  (`decode_render` witnesses via `#guard` and proved structural lemmas) and fail-closed rejection
  of foreign/unstructured text (`decode_none_of_foreign`).

Pure: no I/O, no heuristic, no numeric cap.
-/

@[expose] public section

namespace LungSpec.MemoryNote

/-! ## Evidence and Facts resolution -/

/-- A typed pointer into a run's `SessionFacts`. -/
inductive EvidenceRef where
  | brief
  | outcome
  | report
  | gate (name : String)
  | round (n : Nat)
  | failure (kind : String)
  | recalledNote (n : Nat)
  deriving DecidableEq, Repr

/-- Provenance of a note: the run that produced it and the typed fact it cites. -/
structure Evidence where
  runId : String
  what : EvidenceRef
  deriving DecidableEq, Repr

/-- Minimal typed view of `SessionFacts` needed to resolve `Evidence` pointers. -/
structure Facts where
  runId : String
  hasBrief : Bool := false
  hasOutcome : Bool := false
  hasReport : Bool := false
  gates : List String := []
  rounds : List Nat := []
  failures : List String := []
  recalledNotes : List Nat := []
  deriving DecidableEq, Repr

/-- Resolve an `EvidenceRef` against `Facts`. -/
def Facts.hasRef (f : Facts) : EvidenceRef → Bool
  | .brief => f.hasBrief
  | .outcome => f.hasOutcome
  | .report => f.hasReport
  | .gate name => f.gates.contains name
  | .round n => f.rounds.contains n
  | .failure kind => f.failures.contains kind
  | .recalledNote n => f.recalledNotes.contains n

/-- Resolve an `Evidence` entry against `Facts`: run id must be non-empty, match `f.runId`,
    and its `what` pointer must exist in `f`. -/
def Facts.has (f : Facts) (e : Evidence) : Bool :=
  !e.runId.isEmpty && e.runId == f.runId && f.hasRef e.what

/-! ## Note classification, target bank, and decay -/

/-- Memory note kind (decision 0076): `Procedure` and `Rule` are refined out of memory. -/
inductive Kind where
  | fact
  | observation
  | preference
  deriving DecidableEq, Repr

def Kind.word : Kind → String
  | .fact => "fact"
  | .observation => "observation"
  | .preference => "preference"

def Kind.ofWord? : String → Option Kind
  | "fact" => some .fact
  | "observation" => some .observation
  | "preference" => some .preference
  | _ => none

/-- Proposed target bank scope (the reflector's proposal; final routing is the judge's choice). -/
inductive Target where
  | cls
  | domain
  | identity
  deriving DecidableEq, Repr

def Target.word : Target → String
  | .cls => "class"
  | .domain => "domain"
  | .identity => "identity"

def Target.ofWord? : String → Option Target
  | "class" => some .cls
  | "domain" => some .domain
  | "identity" => some .identity
  | _ => none

/-- Decay classification of a note. `state` means current/ephemeral state and is never storable. -/
inductive Decay where
  | durable
  | untilDate (date : Std.Time.PlainDate)
  | state
  deriving DecidableEq, Repr

/-! ## Note and RawNote -/

/-- Non-empty predicate for admission fields (`statement`, `appliesWhen`, `targetRole`, `doDifferently`):
    must contain at least one non-whitespace character. -/
def nonEmptyField (s : String) : Bool :=
  s.toList.any (fun c => !c.isWhitespace)

/-- A validated memory note with non-empty evidence (`evidenceHead :: evidenceTail`) and
    admission fields (`statement`, `appliesWhen`, `targetRole`, `doDifferently`). -/
structure Note where
  statement : String
  appliesWhen : String
  targetRole : String
  doDifferently : String
  evidenceHead : Evidence
  evidenceTail : List Evidence := []
  kind : Kind
  bank : Target
  confidence : Nat
  decays : Decay
  deriving DecidableEq, Repr

/-- All evidence entries of a `Note` (non-empty by construction). -/
def Note.evidence (n : Note) : List Evidence :=
  n.evidenceHead :: n.evidenceTail

/-- Whether a `Note` is storable: `decays = state` is never storable, and all admission fields
    must be non-empty. -/
def Note.storable (n : Note) : Bool :=
  match n.decays with
  | .state => false
  | _ =>
    nonEmptyField n.statement &&
    nonEmptyField n.appliesWhen &&
    nonEmptyField n.targetRole &&
    nonEmptyField n.doDifferently

/-- Raw candidate note before evidence resolution and field validation. -/
structure RawNote where
  statement : String
  appliesWhen : String
  targetRole : String
  doDifferently : String
  evidence : List Evidence
  kind : Kind
  bank : Target
  confidence : Nat
  decays : Decay
  deriving DecidableEq, Repr

/-- Smart constructor: builds a `Note` iff `raw` has non-empty `evidence`, non-empty admission
    fields, and every `Evidence` entry resolves in `facts`. -/
def Note.ofRaw? (facts : Facts) (raw : RawNote) : Option Note :=
  if nonEmptyField raw.statement &&
     nonEmptyField raw.appliesWhen &&
     nonEmptyField raw.targetRole &&
     nonEmptyField raw.doDifferently then
    match raw.evidence with
    | [] => none
    | e :: es =>
      if (e :: es).all facts.has then
        some
          { statement := raw.statement
            appliesWhen := raw.appliesWhen
            targetRole := raw.targetRole
            doDifferently := raw.doDifferently
            evidenceHead := e
            evidenceTail := es
            kind := raw.kind
            bank := raw.bank
            confidence := raw.confidence
            decays := raw.decays }
      else
        none
  else
    none

/-! ## Structural character-splitting, escaping, and Date codecs -/

/-- Structural character split over `List Char` (kernel-reducible, unlike `String.splitOn`). -/
def splitChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitChar sep cs
    else match splitChar sep cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

/-- Split a string on a single character `sep` (kernel-reducible). -/
def splitOnChar (sep : Char) (s : String) : List String :=
  (splitChar sep s.toList).map String.ofList

def pad4 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

def pad2 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (2 - s.length) '0') ++ s

/-- Render a `Std.Time.PlainDate` as `YYYY-MM-DD`. -/
def renderDate (d : Std.Time.PlainDate) : String :=
  pad4 d.year.toNat ++ "-" ++ pad2 d.month.val.toNat ++ "-" ++ pad2 d.day.val.toNat

/-- Parse `YYYY-MM-DD` into `Std.Time.PlainDate` (total, fail-closed). -/
def parseDate? (s : String) : Option Std.Time.PlainDate :=
  match splitOnChar '-' s with
  | [ys, ms, ds] =>
    if ys.length == 4 && ms.length == 2 && ds.length == 2 then
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
        if hm : 1 ≤ m ∧ m ≤ 12 then
          if hd : 1 ≤ d ∧ d ≤ 31 then
            Std.Time.PlainDate.ofYearMonthDay? (Int.ofNat y) (.ofNat m hm) (.ofNat d hd)
          else none
        else none
      | _, _, _ => none
    else none
  | _ => none

/-- Render an `EvidenceRef` into its compact canonical token. -/
def EvidenceRef.render : EvidenceRef → String
  | .brief => "brief"
  | .outcome => "outcome"
  | .report => "report"
  | .gate name => "gate:" ++ name
  | .round n => "round:" ++ toString n
  | .failure kind => "failure:" ++ kind
  | .recalledNote n => "recalled:" ++ toString n

/-- Parse an `EvidenceRef` token (fail-closed). -/
def EvidenceRef.decode? (s : String) : Option EvidenceRef :=
  match s.toList with
  | ['b', 'r', 'i', 'e', 'f'] => some .brief
  | ['o', 'u', 't', 'c', 'o', 'm', 'e'] => some .outcome
  | ['r', 'e', 'p', 'o', 'r', 't'] => some .report
  | 'g' :: 'a' :: 't' :: 'e' :: ':' :: rest => some (.gate (String.ofList rest))
  | 'r' :: 'o' :: 'u' :: 'n' :: 'd' :: ':' :: rest => (String.ofList rest).toNat?.map .round
  | 'f' :: 'a' :: 'i' :: 'l' :: 'u' :: 'r' :: 'e' :: ':' :: rest => some (.failure (String.ofList rest))
  | 'r' :: 'e' :: 'c' :: 'a' :: 'l' :: 'l' :: 'e' :: 'd' :: ':' :: rest => (String.ofList rest).toNat?.map .recalledNote
  | _ => none

def Decay.render : Decay → String
  | .durable => "durable"
  | .untilDate d => "until:" ++ renderDate d
  | .state => "state"

def Decay.decode? (s : String) : Option Decay :=
  match s.toList with
  | ['d', 'u', 'r', 'a', 'b', 'l', 'e'] => some .durable
  | ['s', 't', 'a', 't', 'e'] => some .state
  | 'u' :: 'n' :: 't' :: 'i' :: 'l' :: ':' :: rest => (parseDate? (String.ofList rest)).map .untilDate
  | _ => none

/-- Escape `\`, `\n`, `|`, and `=` so any single-line or multi-line string round-trips
    through line- and pipe-delimited storage without ambiguity. -/
def escapeChars : List Char → List Char
  | [] => []
  | '\\' :: cs => '\\' :: '\\' :: escapeChars cs
  | '\n' :: cs => '\\' :: 'n' :: escapeChars cs
  | '|'  :: cs => '\\' :: 'p' :: escapeChars cs
  | '='  :: cs => '\\' :: 'e' :: escapeChars cs
  | c    :: cs => c :: escapeChars cs

def escapeField (s : String) : String :=
  String.ofList (escapeChars s.toList)

def unescapeChars : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'n' :: rest => ('\n' :: ·) <$> unescapeChars rest
  | '\\' :: 'p' :: rest => ('|' :: ·) <$> unescapeChars rest
  | '\\' :: 'e' :: rest => ('=' :: ·) <$> unescapeChars rest
  | '\\' :: '\\' :: rest => ('\\' :: ·) <$> unescapeChars rest
  | '\\' :: _ => none
  | '\n' :: _ => none
  | '|' :: _ => none
  | '=' :: _ => none
  | c :: rest => (c :: ·) <$> unescapeChars rest

def unescapeField? (s : String) : Option String :=
  String.ofList <$> unescapeChars s.toList

def renderEvidenceItem (e : Evidence) : String :=
  escapeField e.runId ++ "=" ++ escapeField e.what.render

def decodeEvidenceItem? (s : String) : Option Evidence := do
  match splitOnChar '=' s with
  | [rEsc, wEsc] =>
    let r ← unescapeField? rEsc
    let wStr ← unescapeField? wEsc
    let w ← EvidenceRef.decode? wStr
    pure ⟨r, w⟩
  | _ => none

def renderEvidenceList (es : List Evidence) : String :=
  String.intercalate "|" (es.map renderEvidenceItem)

def decodeEvidenceList? (s : String) : Option (List Evidence) :=
  if s.isEmpty then none
  else (splitOnChar '|' s).mapM decodeEvidenceItem?

/-! ## Canonical Note.render / Note.decode -/

/-- Canonical provenance header line:
    `note of run <id>, kind <k>, bank <b>, evidence <e>, decays <d>` -/
def Note.headerLine (n : Note) : String :=
  "note of run " ++ escapeField n.evidenceHead.runId ++
    ", kind " ++ n.kind.word ++
    ", bank " ++ n.bank.word ++
    ", evidence " ++ escapeField n.evidenceHead.what.render ++
    ", decays " ++ n.decays.render

/-- Canonical stored text of a `Note`.
    First line is `Note.headerLine n`; subsequent lines carry the structured fields. -/
def Note.render (n : Note) : String :=
  String.intercalate "\n"
    [ n.headerLine
    , "statement: " ++ escapeField n.statement
    , "applies_when: " ++ escapeField n.appliesWhen
    , "target_role: " ++ escapeField n.targetRole
    , "do_differently: " ++ escapeField n.doDifferently
    , "kind: " ++ n.kind.word
    , "bank: " ++ n.bank.word
    , "confidence: " ++ toString n.confidence
    , "decays: " ++ n.decays.render
    , "evidence: " ++ renderEvidenceList n.evidence
    ]

def stripPrefixList? (pfx cs : List Char) : Option String :=
  if pfx.isPrefixOf cs then some (String.ofList (cs.drop pfx.length)) else none

def stripPrefix? (pfx s : String) : Option String :=
  stripPrefixList? pfx.toList s.toList

/-- Decode a canonical `Note.render` string. Fails closed (`none`) on any foreign/unstructured
    text, missing/mismatched header, or malformed field. -/
def Note.decode (s : String) : Option Note :=
  match splitOnChar '\n' s with
  | [hdr, lStmt, lAw, lTr, lDd, lKind, lBank, lConf, lDec, lEv] =>
    match stripPrefix? "statement: " lStmt,
          stripPrefix? "applies_when: " lAw,
          stripPrefix? "target_role: " lTr,
          stripPrefix? "do_differently: " lDd,
          stripPrefix? "kind: " lKind,
          stripPrefix? "bank: " lBank,
          stripPrefix? "confidence: " lConf,
          stripPrefix? "decays: " lDec,
          stripPrefix? "evidence: " lEv with
    | some stmtEsc, some awEsc, some trEsc, some ddEsc,
      some kindStr, some bankStr, some confStr, some decStr, some evStr =>
      match unescapeField? stmtEsc, unescapeField? awEsc, unescapeField? trEsc, unescapeField? ddEsc,
            Kind.ofWord? kindStr, Target.ofWord? bankStr, confStr.toNat?,
            Decay.decode? decStr, decodeEvidenceList? evStr with
      | some stmt, some aw, some tr, some dd,
        some kind, some bank, some conf, some dec, some (eh :: et) =>
        let note : Note :=
          { statement := stmt
            appliesWhen := aw
            targetRole := tr
            doDifferently := dd
            evidenceHead := eh
            evidenceTail := et
            kind := kind
            bank := bank
            confidence := conf
            decays := dec }
        if hdr == note.headerLine then some note else none
      | _, _, _, _, _, _, _, _, _ => none
    | _, _, _, _, _, _, _, _, _ => none
  | _ => none

/-! ## Theorems -/

/-- Every `Note` has a non-empty evidence list by construction. -/
theorem evidence_ne_nil (n : Note) : n.evidence ≠ [] := by
  simp [Note.evidence]

/-- If any evidence pointer in `raw.evidence` does not resolve in `facts`, `ofRaw?` returns `none`. -/
theorem ofRaw_none_of_unresolved (facts : Facts) (raw : RawNote)
    (e : Evidence) (he : e ∈ raw.evidence) (hbad : facts.has e = false) :
    Note.ofRaw? facts raw = none := by
  unfold Note.ofRaw?
  split
  · cases h : raw.evidence with
    | nil => simp [h] at he
    | cons x xs =>
      have hne : (x :: xs).all facts.has = false := by
        rw [List.all_eq_false]
        exact ⟨e, h ▸ he, by simp [hbad]⟩
      simp [hne]
  · rfl

/-- If `ofRaw? facts raw = some n`, every evidence entry of `n` resolves in `facts`. -/
theorem ofRaw_some_resolves (facts : Facts) (raw : RawNote) (n : Note)
    (h : Note.ofRaw? facts raw = some n) :
    ∀ e ∈ n.evidence, facts.has e = true := by
  unfold Note.ofRaw? at h
  split at h
  · cases hev : raw.evidence with
    | nil => simp [hev] at h
    | cons x xs =>
      simp only [hev] at h
      split at h
      · rename_i hall
        injection h with hn
        subst hn
        intro e he
        exact List.all_eq_true.mp hall e he
      · contradiction
  · contradiction

/-- A note with `decays = .state` is never storable. -/
theorem state_not_storable (n : Note) (hs : n.decays = .state) :
    n.storable = false := by
  simp [Note.storable, hs]

/-- Escaping followed by unescaping is the identity on any character list. -/
theorem unescapeChars_escapeChars (cs : List Char) :
    unescapeChars (escapeChars cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h1 : c = '\\'
    · subst h1; simp [escapeChars, unescapeChars, ih]
    · by_cases h2 : c = '\n'
      · subst h2; simp [escapeChars, unescapeChars, ih]
      · by_cases h3 : c = '|'
        · subst h3; simp [escapeChars, unescapeChars, ih]
        · by_cases h4 : c = '='
          · subst h4; simp [escapeChars, unescapeChars, ih]
          · simp [escapeChars, h1, unescapeChars, ih]

/-- Escaping followed by unescaping is the identity on any `String`. -/
theorem unescapeField_escapeField (s : String) :
    unescapeField? (escapeField s) = some s := by
  simp [unescapeField?, escapeField, unescapeChars_escapeChars]

/-- `Kind.ofWord?` inverts `Kind.word`. -/
theorem kind_ofWord_word (k : Kind) : Kind.ofWord? k.word = some k := by
  cases k <;> rfl

/-- `Target.ofWord?` inverts `Target.word`. -/
theorem target_ofWord_word (t : Target) : Target.ofWord? t.word = some t := by
  cases t <;> rfl

/-- Every `Note.headerLine` starts with `"note of run "`. -/
theorem headerLine_isPrefix (n : Note) :
    "note of run ".toList.isPrefixOf n.headerLine.toList = true := by
  simp [Note.headerLine]

/-- A text whose first line does not start with `"note of run "` decodes to `none`. -/
theorem decode_none_of_foreign (s : String)
    (h : ¬ (("note of run ".toList).isPrefixOf ((splitOnChar '\n' s).headD "").toList)) :
    Note.decode s = none := by
  unfold Note.decode
  cases hsplit : splitOnChar '\n' s with
  | nil => rfl
  | cons hdr rest =>
    cases rest with
    | nil => rfl
    | cons l2 r2 =>
      cases r2 with
      | nil => rfl
      | cons l3 r3 =>
        cases r3 with
        | nil => rfl
        | cons l4 r4 =>
          cases r4 with
          | nil => rfl
          | cons l5 r5 =>
            cases r5 with
            | nil => rfl
            | cons l6 r6 =>
              cases r6 with
              | nil => rfl
              | cons l7 r7 =>
                cases r7 with
                | nil => rfl
                | cons l8 r8 =>
                  cases r8 with
                  | nil => rfl
                  | cons l9 r9 =>
                    cases r9 with
                    | nil => rfl
                    | cons l10 r10 =>
                      cases r10 with
                      | cons _ _ => rfl
                      | nil =>
                        dsimp only
                        split
                        · split
                          · split
                            · rename_i hh
                              exfalso
                              have hhdr := eq_of_beq hh
                              rw [hsplit] at h
                              simp only [List.headD] at h
                              rw [hhdr] at h
                              exact h (headerLine_isPrefix _)
                            · rfl
                          · rfl
                        · rfl

/-! ## Non-vacuity witnesses -/

private def sampleDate? : Option Std.Time.PlainDate :=
  Std.Time.PlainDate.ofYearMonthDay? 2026 11 22

private def sampleFacts : Facts :=
  { runId := "run-42"
    hasBrief := true
    hasOutcome := true
    gates := ["tier1"]
    rounds := [1] }

private def sampleRaw : RawNote :=
  { statement := "given is a reserved keyword in Lean 4.35.0"
    appliesWhen := "writing a Lean spec parameter"
    targetRole := "engineer"
    doDifferently := "name the parameter supplied instead"
    evidence := [⟨"run-42", .gate "tier1"⟩]
    kind := .fact
    bank := .cls
    confidence := 900
    decays := .durable }

private def sampleRawUntil? : Option RawNote :=
  sampleDate?.map fun d => { sampleRaw with decays := .untilDate d }

private def sampleRawState : RawNote :=
  { sampleRaw with decays := .state }

private def sampleRawBadEvidence : RawNote :=
  { sampleRaw with evidence := [⟨"run-42", .gate "nonexistent"⟩] }

private def sampleRawEmptyField : RawNote :=
  { sampleRaw with appliesWhen := "   " }

#guard (Note.ofRaw? sampleFacts sampleRaw).isSome == true
#guard (Note.ofRaw? sampleFacts sampleRawBadEvidence) == none
#guard (Note.ofRaw? sampleFacts sampleRawEmptyField) == none
#guard ((Note.ofRaw? sampleFacts sampleRaw).map Note.storable) == some true
#guard ((Note.ofRaw? sampleFacts sampleRawState).map Note.storable) == some false
#guard ((Note.ofRaw? sampleFacts sampleRaw).bind fun n => Note.decode (Note.render n)) ==
    Note.ofRaw? sampleFacts sampleRaw
#guard (sampleRawUntil?.bind fun r =>
    (Note.ofRaw? sampleFacts r).bind fun n => Note.decode (Note.render n)) ==
    (sampleRawUntil?.bind fun r => Note.ofRaw? sampleFacts r)
#guard (sampleRawUntil?.bind fun r => Note.ofRaw? sampleFacts r).isSome == true
#guard Note.decode "legacy unstructured note text" == none

private def sampleNote : Note :=
  { statement := sampleRaw.statement
    appliesWhen := sampleRaw.appliesWhen
    targetRole := sampleRaw.targetRole
    doDifferently := sampleRaw.doDifferently
    evidenceHead := ⟨"run-42", .gate "tier1"⟩
    evidenceTail := []
    kind := sampleRaw.kind
    bank := sampleRaw.bank
    confidence := sampleRaw.confidence
    decays := sampleRaw.decays }

private def sampleNoteState : Note :=
  { sampleNote with decays := .state }

/-- Non-vacuity for `evidence_ne_nil`, `ofRaw_some_resolves`, `headerLine_isPrefix`, `kind_ofWord_word`, and `target_ofWord_word`. -/
example :
    Note.ofRaw? sampleFacts sampleRaw = some sampleNote ∧
    (∀ e ∈ sampleNote.evidence, sampleFacts.has e = true) ∧
    sampleNote.evidence ≠ [] ∧
    "note of run ".toList.isPrefixOf sampleNote.headerLine.toList = true ∧
    Kind.ofWord? Kind.fact.word = some .fact ∧
    Target.ofWord? Target.cls.word = some .cls := by
  have hraw : Note.ofRaw? sampleFacts sampleRaw = some sampleNote := by decide
  exact ⟨hraw,
    ofRaw_some_resolves sampleFacts sampleRaw sampleNote hraw,
    evidence_ne_nil sampleNote,
    headerLine_isPrefix sampleNote,
    kind_ofWord_word .fact,
    target_ofWord_word .cls⟩

/-- Non-vacuity for `ofRaw_none_of_unresolved`: an unresolved evidence pointer makes `ofRaw?` return `none`. -/
example :
    ⟨"run-42", .gate "nonexistent"⟩ ∈ sampleRawBadEvidence.evidence ∧
    sampleFacts.has ⟨"run-42", .gate "nonexistent"⟩ = false ∧
    Note.ofRaw? sampleFacts sampleRawBadEvidence = none := by
  have hmem : ⟨"run-42", .gate "nonexistent"⟩ ∈ sampleRawBadEvidence.evidence := by decide
  have hbad : sampleFacts.has ⟨"run-42", .gate "nonexistent"⟩ = false := by decide
  exact ⟨hmem, hbad, ofRaw_none_of_unresolved sampleFacts sampleRawBadEvidence _ hmem hbad⟩

/-- Non-vacuity for `state_not_storable`: a note with `decays = .state` is not storable. -/
example :
    sampleNoteState.decays = .state ∧
    sampleNoteState.storable = false :=
  ⟨rfl, state_not_storable sampleNoteState rfl⟩

/-- Non-vacuity for `unescapeChars_escapeChars` and `unescapeField_escapeField`: escaping special characters round-trips. -/
example :
    unescapeChars (escapeChars "a|b=c\\d\ne".toList) = some "a|b=c\\d\ne".toList ∧
    unescapeField? (escapeField "a|b=c\\d\ne") = some "a|b=c\\d\ne" :=
  ⟨unescapeChars_escapeChars _, unescapeField_escapeField _⟩

/-- Non-vacuity for `decode_none_of_foreign`: unstructured text without the canonical header decodes to `none`. -/
example :
    ¬ (("note of run ".toList).isPrefixOf ((splitOnChar '\n' "legacy unstructured note text").headD "").toList) ∧
    Note.decode "legacy unstructured note text" = none := by
  have hfor : ¬ (("note of run ".toList).isPrefixOf ((splitOnChar '\n' "legacy unstructured note text").headD "").toList) := by
    decide
  exact ⟨hfor, decode_none_of_foreign "legacy unstructured note text" hfor⟩

end LungSpec.MemoryNote
