import LeanJson.Compat
import LungSpec.ReviewEvidence
import VbmWork
import VbmWorkProofs.Review
/-! # ReviewWire: the typed contract of a reviewer (decision 0030)

A reviewer is a lung agent with a *viewpoint* (0030 section 1), and what it reports is **typed data**, never prose for a
caller to parse: a `Review` is the findings of one reviewer in one round, each a `Finding` — the `declaration` it is
about, the `severity` the reviewer itself rates it (`fix` or `note`) and `why`. The `verdict` is the **truth table** over
those findings, and the wire is `decode`: the reviewer's answer under a JSON-schema structured output (`schema`) is an
object whose only key is `findings`, an array of objects with exactly the keys `declaration`, `severity` and `why`,
or a disjoint `request_evidence` object that can only block, never approve.

* **The table.** `blocked` when a finding is a `fix`, else `clean` when there is no finding, else `notes`; only a `fix`
  blocks (`blocked_iff`), findings that are all `note`s are `notes` (`notes_only`), and one finding more never improves
  a verdict (`verdict_mono_of_add`).
* **Fail closed.** A reply that could not be decoded is `unreviewed`, never `clean`: a reviewer that did not answer is
  an error, never an approval (`error_unreviewed`, `unreviewed_ne_clean`). `decode` never repairs, defaults or guesses: a
  missing key, a second key, a field that is no string or a severity that is neither `fix` nor `note` is a
  `DecodeError` (`extra_key_rejected`, `severity_rejected`, `severity_rejected_in_finding`), and a finding
  written twice is read by the toolchain's object reader, which this contract neither re-implements nor second-guesses.

What is **not** proved: that an object holding a key twice is rejected, or that it holds two members at all — the
toolchain's object type is a sorted map of private structure, and the sizes this module decides are the sizes of
objects written by name; that a host serves `decode` and `schema` at the process boundary; and that a model's
structured output honours the schema it is sent (the provider's contract, `docs/trust-boundary.md`). Pure: no I/O, no
heuristic, no number. Wired by `LungSpec.ReviewTool` (the `report_findings` tool and the journal reader) and `Lung.Ports.reportPort`. -/

namespace LungSpec.ReviewWire

/-! ## The typed answer, the verdict and the decode error: the vocabulary package's (`VbmWork`, decision 0037)

The severity, the finding, the review, the verdict and the table that decides it, with the proofs of the table, are `vbm-work`'s; this specification keeps the names it has always used and the wire below. -/
open LeanJson.Compat
open VbmWork (Severity Finding Review hasFix Verdict DecodeError verdict verdictOf hasFix_iff verdict_cases verdict_fix blocked_iff notes_not_blocked verdict_notes verdict_nil verdictOf_error verdictOf_ok unreviewed_not_clean error_not_clean verdict_of_review_ne_unreviewed)

/-! ## The wire -/

namespace DecodeError

/-- The reply is not a JSON object. -/
def notObject : DecodeError := ⟨"the reply is not a JSON object"⟩

/-- The reply must use exactly one of the two disjoint forms. -/
def keys : DecodeError := ⟨"expected findings or a nonblank request_evidence, not both"⟩

/-- A finding has an extra key, lacks one of the three, or is not an object. -/
def shape : DecodeError := ⟨"a finding must have exactly the keys declaration, severity and why"⟩

/-- `severity` is a string and neither "fix" nor "note". (A `severity` that is no string at all is `shape`: the field
is not there to read.) -/
def severity : DecodeError := ⟨"severity must be fix or note"⟩

end DecodeError

/-- **A review with a `fix` added is `blocked`**, whatever it was. -/
theorem verdict_cons_fix (r : Review) (decl why : String) :
    verdict (⟨decl, .fix, why⟩ :: r) = .blocked :=
  verdict_fix (List.mem_cons_self ..) rfl

/-- **A review with a `note` added is never `clean`**: it still has a finding, so the table answers `notes` or
`blocked`. -/
theorem verdict_cons_note_ne_clean (r : Review) (decl why : String) :
    verdict (⟨decl, .note, why⟩ :: r) ≠ .clean := by
  intro hclean
  have hv : verdict (⟨decl, .note, why⟩ :: r) =
      (if hasFix (⟨decl, .note, why⟩ :: r) then Verdict.blocked
        else if (⟨decl, .note, why⟩ :: r).isEmpty then Verdict.clean else Verdict.notes) := rfl
  by_cases hx : hasFix (⟨decl, .note, why⟩ :: r) = true
  · rw [hv, ite_eq_left hx] at hclean
    exact absurd hclean (by decide)
  · rw [hv, ite_eq_right hx] at hclean
    have hem : (⟨decl, .note, why⟩ :: r).isEmpty = false := rfl
    rw [ite_eq_right (by rw [hem]; exact Bool.false_ne_true)] at hclean
    exact absurd hclean (by decide)


/-- **`notes` is at or below `blocked`**, the one step of the ladder monotonicity needs by name. -/
theorem rank_notes_le_blocked : (Verdict.notes : Verdict) ≤ .blocked := Nat.le.step (Nat.le_refl 1)

/-- **Monotone**: one finding more never improves a verdict — it is unchanged or worse. -/
theorem verdict_mono_of_add (f : Finding) (r : Review) : verdict r ≤ verdict (f :: r) := by
  rcases f with ⟨decl, s, why⟩
  by_cases hx : hasFix r = true
  · obtain ⟨g, hg, hfs⟩ := hasFix_iff.mp hx
    have h1 : verdict r = .blocked := by unfold verdict; rw [ite_eq_left hx]
    have h2 : verdict (⟨decl, s, why⟩ :: r) = .blocked :=
      verdict_fix (f := g) (List.mem_cons_of_mem _ hg) hfs
    rw [h1, h2]
    exact Nat.le_refl _
  · by_cases he : r = []
    · subst he
      have h0 : verdict ([] : Review) = .clean := verdict_nil
      rw [h0]
      cases hv' : verdict (⟨decl, s, why⟩ :: []) <;> exact Nat.zero_le _
    · have hn : verdict r = .notes := verdict_notes he (by
        intro g hg hgs
        exact absurd (hasFix_iff.mpr ⟨g, hg, hgs⟩) hx)
      rw [hn]
      by_cases hfix : s = .fix
      · rw [show (⟨decl, s, why⟩ : Finding) = ⟨decl, .fix, why⟩ from by rw [hfix], verdict_cons_fix]
        exact rank_notes_le_blocked
      · have hnc : verdict (⟨decl, s, why⟩ :: r) ≠ .clean := by
          cases s with
          | fix => exact absurd rfl hfix
          | note => simpa using verdict_cons_note_ne_clean r decl why
        cases hv' : verdict (⟨decl, s, why⟩ :: r) with
        | clean => exact absurd hv' hnc
        | notes => exact Nat.le_refl _
        | blocked => exact rank_notes_le_blocked
        | unreviewed => exact absurd hv' (verdict_of_review_ne_unreviewed _)


/-- The three keys of a finding: the wire shape is this list and nothing else. -/
def findingKeys : List String := ["declaration", "severity", "why"]

/-- No key of a finding appears twice in the shape `schema` names. -/
theorem findingKeys_nodup : findingKeys.Nodup := by decide

/-- The one key of the reply's object. -/
def reviewKey : String := "findings"

/-- The entries of a JSON object (its members), or `none` for any other value. The toolchain's object type is a
**sorted** map: it holds each key once, so a reader of this list never resolves two values under one key. -/
def asObject : Json → Option (List (String × Json))
  | .obj t => some t.toList
  | _ => none

/-- **`null` has no members**: `asObject` is `none` on it. -/
theorem asObject_null : asObject (Json.null : Json) = none := rfl

/-- **The entries `asObject` reads off an object are the map's, in its order** — so `asObject` names the members
that `decodeFinding` checks for the three keys and `decode` counts. -/
theorem asObject_obj (t : SMap Json) :
    asObject (Json.obj t) = some t.toList := rfl

/-- A string field of a JSON object; `none` when it is absent or is no string. -/
def field? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- A severity on the wire: `fix` or `note`, and any other text is `DecodeError.severity`. -/
def decodeSeverity (s : String) : Except DecodeError Severity :=
  match Severity.ofName? s with
  | some v => pure v
  | none => throw DecodeError.severity

/-- **Decoding a finding**: an object with exactly the three keys (`findingKeys`), a `severity` exactly `fix` or
`note`, and nothing else — an extra key, a missing one or a value that is no string is `DecodeError.shape`; a
`severity` that is a string and neither `fix` nor `note` is `DecodeError.severity`. Never a repair, never a default. -/
def decodeFinding (j : Json) : Except DecodeError Finding :=
  match asObject j with
  | some kv =>
    if kv.map Prod.fst = findingKeys then
      match field? j "declaration", field? j "severity", field? j "why" with
      | some decl, some sevS, some why => do
        let s ← decodeSeverity sevS
        pure ⟨decl, s, why⟩
      | _, _, _ => throw DecodeError.shape
    else throw DecodeError.shape
  | none => throw DecodeError.shape

def evidenceAnswer (j : Json) : Except DecodeError Review :=
  match ReviewEvidence.question j with
  | some q => .ok (ReviewEvidence.objection q)
  | none => .error DecodeError.keys

theorem evidence_blocked (j : Json) (r : Review) (h : evidenceAnswer j = .ok r) : verdict r = .blocked := by
  unfold evidenceAnswer at h
  split at h
  · cases h; exact ReviewEvidence.not_approval _
  · contradiction

#guard (evidenceAnswer (Json.mkObj [("request_evidence", .str "plans")])).toOption == some (ReviewEvidence.objection "plans")

/-- Ordinary reports retain their exact shape. An evidence request is a blocking
objection for every reader, including those without a supervisor port. -/
def decode : Json → Except DecodeError Review
  | .obj t =>
    if t.size = 1 then
      match t.get? reviewKey with
      | some (.arr xs) => xs.foldrM (fun x acc => do let f ← decodeFinding x; pure (f :: acc)) []
      | none => evidenceAnswer (.obj t)
      | _ => throw DecodeError.keys
    else throw DecodeError.keys
  | _ => throw DecodeError.notObject

/-- **A value that is not an object has no members, so `decodeFinding` answers `DecodeError.shape` for it**:
`asObject` is `none` on it and there is no finding to read. -/
theorem decodeFinding_of_not_object {j : Json} (hj : asObject j = none) :
    decodeFinding j = .error DecodeError.shape := by
  unfold decodeFinding
  rw [hj]
  rfl

/-- **`decode` answers `DecodeError.notObject` for a value that is not an object**, `null` named. -/
theorem decode_null : decode (Json.null : Json) = .error DecodeError.notObject := rfl

/-- One finding, hand built: the object `schema` names. -/
def oneJson (decl sev why : String) : Json :=
  Json.mkObj [("declaration", .str decl), ("severity", .str sev), ("why", .str why)]

/-- The wire's object around a list of findings: its only key is `findings`. -/
def reviewJson (xs : List Json) : Json :=
  Json.obj (SMap.ofList [(reviewKey, Json.arr xs.toArray)])

/-- **A finding on the wire reads back as that finding**: the one finding `oneJson` writes — the three keys of
`findingKeys`, in that order — decodes to its three fields, whole. -/
private theorem finding_smap (decl sev why : String) :
    SMap.ofList [("declaration", Json.str decl), ("severity", Json.str sev), ("why", Json.str why)] =
      ⟨[("declaration", Json.str decl), ("severity", Json.str sev), ("why", Json.str why)]⟩ := by
  simp +decide [SMap.ofList, SMap.empty, SMap.insert, SMap.insertEntry]

theorem decode_one (decl sev why : String) (s : Severity) (hs : sev = s.name) :
    decodeFinding (oneJson decl sev why) = .ok ⟨decl, s, why⟩ := by
  subst hs
  have h : oneJson decl s.name why =
      Json.obj ⟨[("declaration", Json.str decl), ("severity", Json.str s.name), ("why", Json.str why)]⟩ :=
    congrArg Json.obj (finding_smap decl s.name why)
  cases s <;> (rw [h]; rfl)

/-- **A review of one finding reads back as that finding**. -/
theorem decode_one_review (decl : String) (s : Severity) (why : String) :
    decode (reviewJson [oneJson decl s.name why]) = .ok [⟨decl, s, why⟩] := by
  have h : reviewJson [oneJson decl s.name why] =
      Json.obj ⟨[(reviewKey, Json.arr #[oneJson decl s.name why])]⟩ := rfl
  rw [h]
  simp [decode, SMap.size, SMap.get?, SMap.lookup, reviewKey, decode_one decl s.name why s rfl]
  rfl

/-- **A review of two findings reads back as those two findings, in the order they were written**: a `fix` then a
`note`, hand built — the object is written by name, not parsed from text. -/
theorem decode_two :
    decode (reviewJson [oneJson "d1" "fix" "w1", oneJson "d2" "note" "w2"]) =
      .ok [⟨"d1", .fix, "w1"⟩, ⟨"d2", .note, "w2"⟩] := rfl


/-- Exactly one of findings or a verification request. The decoder additionally
refuses blank questions. No second field can ride along with an approval. -/
def schema : Json :=
  Json.mkObj
    [("type", .str "object"),
     ("properties", Json.mkObj [("request_evidence", Json.mkObj [("type", .str "string")]),
       ("findings", Json.mkObj
       [("type", .str "array"),
        ("items", Json.mkObj
          [("type", .str "object"),
           ("properties", Json.mkObj
             [("declaration", Json.mkObj [("type", .str "string")]),
              ("severity", Json.mkObj [("type", .str "string"), ("enum", .arr #[.str "fix", .str "note"])]),
              ("why", Json.mkObj [("type", .str "string")])]),
           ("required", .arr #[.str "declaration", .str "severity", .str "why"]),
           ("additionalProperties", .bool false)])])]),
     ("oneOf", .arr #[Json.mkObj [("required", .arr #[.str "findings"])],
                     Json.mkObj [("required", .arr #[.str "request_evidence"])] ]),
     ("additionalProperties", .bool false)]

/-! ## The contract -/

/-- (a) **The empty review is `clean`**, and it decodes to itself: a reviewer that found nothing. -/
theorem empty_review_clean : verdict ([] : Review) = .clean ∧
    decode (reviewJson []) = .ok ([] : Review) := ⟨verdict_nil, rfl⟩

/-- (b) **A review with a `fix` is `blocked`**. -/
theorem fix_blocks {r : Review} {f : Finding} (h : f ∈ r) (hs : f.severity = .fix) : verdict r = .blocked :=
  verdict_fix h hs

/-- (b) **`blocked` implies a `fix`**: block nothing but what a finding named. -/
theorem blocked_implies_fix {r : Review} (h : verdict r = .blocked) : ∃ f ∈ r, f.severity = .fix :=
  blocked_iff.mp h

/-- (c) **A review of notes only is `notes`**, and is never `blocked`. -/
theorem notes_only {r : Review} (hne : r ≠ []) (hfix : ∀ f ∈ r, f.severity ≠ .fix) :
    verdict r = .notes ∧ verdict r ≠ .blocked :=
  ⟨verdict_notes hne hfix, notes_not_blocked hfix⟩

/-- (d) **Any decode error is `unreviewed`**. -/
theorem error_unreviewed (e : DecodeError) : verdictOf (.error e) = .unreviewed := verdictOf_error e

/-- (d) **`unreviewed` is never `clean`**: an error is no approval. -/
theorem unreviewed_ne_clean (e : Except DecodeError Review) (h : verdictOf e = .unreviewed) :
    verdictOf e ≠ .clean := unreviewed_not_clean e h

/-- (d) **A decode error is `unreviewed` and never `clean`**, stated the way (d) means it: of the error itself, with
no verdict assumed. -/
theorem error_unreviewed_not_clean (d : DecodeError) :
    verdictOf (.error d) = .unreviewed ∧ verdictOf (.error d) ≠ .clean :=
  ⟨verdictOf_error d, error_not_clean d⟩

/-- A reply whose object is written by name: an empty array under `findings` and one second key beside it, which
`schema` refuses. -/
def extraKeyJson (extra : String) : Json :=
  Json.obj (SMap.ofList [(reviewKey, Json.arr #[]), (extra, Json.str "d")])

/-- **(e) A reply whose object holds a second key is rejected**: `decode` reads an object of exactly one member,
and this object — written by name, with the key `findings` and one second key beside it — has two, so the
answer it gives is `DecodeError.keys`. -/
theorem extra_key_rejected :
    decode (extraKeyJson "declaration") = .error DecodeError.keys := by
  unfold extraKeyJson decode
  split
  next t h =>
    rw [ite_eq_right (by
      have ht : t = (SMap.ofList [(reviewKey, Json.arr #[]), ("declaration", Json.str "d")] :
          SMap Json) := (Json.obj.injEq .. ▸ h).symm
      subst ht
      decide)]
    rfl
  next h => exact nomatch (h _ rfl)

/-- The claim of (e) is not vacuous: the object it rejects is what `extraKeyJson` writes, with the key `findings`
`schema` names (an empty array under it) and one second key beside it. -/
theorem extra_key_rejected_witness : extraKeyJson "declaration" =
    Json.obj (SMap.ofList [(reviewKey, Json.arr #[]), ("declaration", Json.str "d")]) :=
  rfl

/-- (f) **A review of two findings reads back as those two findings, in the order they were written**. -/
theorem decode_example :
    decode (reviewJson [oneJson "d1" "fix" "w1", oneJson "d2" "note" "w2"]) =
      .ok [⟨"d1", .fix, "w1"⟩, ⟨"d2", .note, "w2"⟩] := decode_two

/-- (f) **A finding on the wire reads back as that finding**, `declaration`, `severity` and `why` whole. -/
theorem decode_example_one : decodeFinding (oneJson "d1" "fix" "w1") = .ok ⟨"d1", .fix, "w1"⟩ :=
  decode_one "d1" "fix" "w1" .fix rfl

/-- (g) **A severity that is neither `fix` nor `note` is rejected**: never another severity, never a repair. -/
theorem severity_rejected (t : String) (h : t ≠ "fix") (h' : t ≠ "note") :
    decodeSeverity t = .error DecodeError.severity := by
  unfold decodeSeverity
  rw [Severity.ofName?_eq_none h h']
  rfl

/-- A finding written by name, key for key as `oneJson` writes one: `declaration`, `severity`, `why`. -/
def findingOf (decl sev why : String) : SMap Json :=
  SMap.ofList [("declaration", Json.str decl), ("severity", Json.str sev), ("why", Json.str why)]

/-- **`decodeFinding` on a finding written by name keeps its `severity` for `decodeSeverity`**: the three keys are
there in order and the three fields are the ones written, so the severity's own decoding is the only thing left. -/
theorem decodeFinding_findingOf (decl sev why : String) :
    decodeFinding (Json.obj (findingOf decl sev why)) =
      (do let s ← decodeSeverity sev; pure (⟨decl, s, why⟩ : Finding)) := by
  unfold decodeFinding
  have hf : findingOf decl sev why =
      ⟨[("declaration", Json.str decl), ("severity", Json.str sev), ("why", Json.str why)]⟩ :=
    finding_smap decl sev why
  rw [hf]
  rfl

/-- **(g) `decodeFinding` rejects a finding whose severity is not one of the two names**, with
`DecodeError.severity`: never a repair, never another severity. -/
theorem severity_rejected_in_finding (t : String) (h : t ≠ "fix") (h' : t ≠ "note") (decl why : String) :
    decodeFinding (Json.obj (findingOf decl t why)) = .error DecodeError.severity := by
  rw [decodeFinding_findingOf decl t why, severity_rejected t h h']
  rfl

/-- The claim of (g) is not vacuous: `high` is neither name, and the finding carrying it is written by name with the
three keys, a `d` and a `w` around it. -/
theorem severity_rejected_in_finding_witness :
    decodeFinding (Json.obj (findingOf "d" "high" "w")) = .error DecodeError.severity :=
  severity_rejected_in_finding "high" (by decide) (by decide) "d" "w"

/-- (h) **Adding a finding never improves the verdict**: `clean ≤ notes ≤ blocked`. -/
theorem add_never_improves (f : Finding) (r : Review) : verdict r ≤ verdict (f :: r) :=
  verdict_mono_of_add f r

/-- (h) **A `fix` added never improves the verdict**: the outcome is `blocked`. -/
theorem add_fix_blocked (r : Review) (decl why : String) :
    verdict (⟨decl, .fix, why⟩ :: r) = .blocked := verdict_cons_fix r decl why

/-- (h) **A `note` added to a review is never `clean`**. -/
theorem add_note_not_clean (r : Review) (decl why : String) :
    verdict (⟨decl, .note, why⟩ :: r) ≠ .clean := verdict_cons_note_ne_clean r decl why

end LungSpec.ReviewWire
