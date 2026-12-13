import LungSpec.PathGuard
import LungSpec.Stored
import LungSpec.Codec
import VbmWorkProofs.Outcome
/-! # The typed outcome: how a run ends (docs/decisions/0020-typed-outcomes.md)

Every run ends in **exactly one typed outcome**, a closed sum of four: `done`, `doneWithAssumptions`, `blocked (kind, reason)`, `needsClarification (question, default)`. The harness reads the outcome, never a
paragraph: a requester learns *done or not, and why* from the constructor and its closed `Kind`, not from words.

* **Closed** (`Tag.mem_all`, `Kind.mem_all`, `Kind.ofName_name`): four tags, fourteen blocked kinds, each with one name; a word that names none is refused, there is no default.
* **The model names what only the model can know** (`parse_byModel`): of the fourteen kinds the model may claim six (what a requester acts on differently); `badPath`, `budget`, `runFailed`, `noFinish`, `providerStall`, `fuse`,
  `noProgress` and `unpriced` are the harness's own and `parse` never produces them from a model's arguments.
* **Nothing the parser trusts is free text** (`decodeRaw_tag`, `decodeRaw_kind`): the tag and the kind are read from the typed fields `outcome` and `kind` alone, and only by a table (`Tag.ofName`, `Kind.ofName`). The
  free-text fields (`reason`, `question`, `default`, each assumption, each quoted span) are bounded and shown to a reader; none of them decides a constructor, a kind, or what the machine does next.
* **Non-empty, never cut** (`parse_ok`, `decode_ok`): no text and no list is cut or capped (no physical limit exists here, so none is allowed): the whole reason, question and every assumption is stored in the journal and reported; if a reader's context needs it short, the existing fold shows the head and says how to read the rest (`Store.excerpt`). An outcome with no assumption, no reason, no question or no default is not an outcome
  (`doneWithAssumptions` with nothing assumed is `done`; `blocked` without a reason is a shrug; `needsClarification` without a default is a stall). The call refuses it (`valid` is `parse.isSome`) and the
  model tries again.
* **The journal reads it back** (`decodeRaw_toJson`, `decode_toJson`): the record a run ends with (`Entry.record "outcome"`, `finalize`) decodes to the outcome that was written.
* **The one end** (`finalize_once`): the record is written the first time a run ends and never again (the report is set once, `HostDrive.firstReport`).
* **Every end is an outcome** (`ofReport`, a total function; `ofReport_ok`): a reply that carries a valid `finish` call is that call's outcome (`ofReport_finish`); a failure is `blocked` with a kind
  (`ofFailure`: a spent budget is `budget`); a reply without a valid `finish` is `blocked` too: `budget` when it was the final call (**a cut-off is forced to end in one**, `ofReport_final`), `noFinish` otherwise,
  carrying the model's last words, whole, as the reason.

What is **not** proved: that `Json.compress` and `Json.parse` are inverse on text (the toolchain); that the harness calls `finalize` at the run's end (`Interp.drive`); that a quoted span occurs in the result it cites
(the harness checks that a cited call exists, `unknownRefs`, not what it said). -/
open LeanJson.Compat

namespace LungSpec.Outcome

/-! ## The alphabet -/

/-! The tags and the kinds, their words and the proofs that they are closed and one to one, are the vocabulary package's (`VbmWork`, decision 0037): re-exported here under the names this specification has always used. -/
open VbmWork (Tag Kind)

/-! ## The outcome -/

/-! The cited tool result, the outcome, its tag, its citations and what makes it well formed are the vocabulary package's (`VbmWork`, decision 0037): the names this specification has always used are kept for them. -/
open VbmWork (Outcome Citation fullOk)

abbrev Evidence := Citation
abbrev evOk := VbmWork.citationsOk

/-- The call ids an outcome cites (the package calls them citations). -/
def _root_.VbmWork.Outcome.evidence (o : Outcome) : List Evidence := o.citations

/-! ## The words on the wire: the `finish` call's arguments, and the journal's record

One shape for both: `{"outcome": tag, "assumptions": [..], "kind": .., "reason": .., "question": .., "default": .., "evidence": [{"call": .., "span": ..}]}`, the fields each tag reads. -/

def _root_.VbmWork.Citation.toJson (e : Evidence) : Json := Json.mkObj [("call", e.call), ("span", e.span)]

def evJson (ev : List Evidence) : Json := Json.arr (ev.map Citation.toJson).toArray

def _root_.VbmWork.Outcome.fields : Outcome → List (String × Json)
  | .done ev => [("outcome", "done"), ("evidence", evJson ev)]
  | .doneWithAssumptions as ev => [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (as.map Json.str).toArray), ("evidence", evJson ev)]
  | .blocked k r ev => [("outcome", "blocked"), ("kind", k.name), ("reason", r), ("evidence", evJson ev)]
  | .needsClarification q d ev => [("outcome", "needs_clarification"), ("question", q), ("default", d), ("evidence", evJson ev)]

def _root_.VbmWork.Outcome.toJson (o : Outcome) : Json := Json.mkObj o.fields

def getS (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption.bind (·.getStr?.toOption)
def getL (j : Json) (k : String) : Option (List Json) := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).map (·.toList)

def Evidence.ofJson (j : Json) : Option Evidence := do
  pure ⟨← getS j "call", (getS j "span").getD ""⟩

/-- The cited evidence: absent is none cited; present, every entry must read. -/
def evidenceOf (j : Json) : Option (List Evidence) :=
  match j.getObjVal? "evidence" with
  | .error _ => some []
  | .ok v => do (← v.getArr?.toOption).toList.mapM Evidence.ofJson

/-- The fields a tag reads. -/
def decodeBody (j : Json) (ev : List Evidence) : Tag → Option Outcome
  | .done => some (.done ev)
  | .doneWithAssumptions => (getL j "assumptions").bind fun l => (l.mapM fun x => (Json.getStr? x).toOption).map fun as => .doneWithAssumptions as ev
  | .blocked => (getS j "kind").bind fun kn => (Kind.ofName kn).bind fun k => (getS j "reason").map fun r => .blocked k r ev
  | .needsClarification => (getS j "question").bind fun q => (getS j "default").map fun d => .needsClarification q d ev

/-- Read an outcome's typed fields: the tag and the kind by their tables, nothing else decides. No bound is checked here (`decode`, `parse`). -/
def decodeRaw (j : Json) : Option Outcome :=
  (evidenceOf j).bind fun ev => (getS j "outcome").bind fun s => (Tag.ofName s).bind fun t => decodeBody j ev t

/-- The journal's reader: exactly what `toJson` writes of a well-formed outcome, any kind. -/
def decode (j : Json) : Option Outcome := (decodeRaw j).filter Outcome.ok

/-- **A model's `finish` arguments** as an outcome: the typed fields, whole, well-formed, and a kind only of the model's own. `none` refuses the call (a call whose arguments do not fit is answered as bad arguments). -/
def parse (j : Json) : Option Outcome :=
  (decodeRaw j).filter fun o => o.ok && match o with | .blocked k _ _ => k.byModel | _ => true

/-! ## The report: how a run's end becomes its one outcome -/

/-- The words a failed run's reason has (its kind, as the machine names it). -/
def failureName : FailureKind → String
  | .contentPolicy => "contentPolicy" | .refusal => "refusal" | .auth => "auth" | .forbidden => "forbidden" | .overflow => "overflow" | .quota => "quota" | .config => "config"
  | .provider => "provider" | .doomLoop => "doomLoop" | .interrupted => "interrupted" | .budgetExhausted => "budgetExhausted" | .oversized => "oversized"
  | .notAccepting => "notAccepting" | .queueFull => "queueFull" | .providerStall => "providerStall" | .off => "off"

def failedReason (k : FailureKind) : String :=
  match k with
  | .providerStall => "the run failed: providerStall: the model route did not answer (no byte received within the call deadline, and again on its one retry), so the run was ended and no model call completed. What to do: retry the item later, or give it another route"
  | _ => "the run failed: " ++ failureName k

/-- A failure's kind of block: a spent budget is `budget`; a refused credential, permission or spend is `noAccess`; the rest is `runFailed`. -/
def ofFailure : FailureKind → Kind
  | .budgetExhausted => .budget
  | .providerStall => .providerStall
  | .auth | .forbidden | .quota => .noAccess
  | _ => .runFailed

/-- The name of the tool that ends a run. -/
def finishName : String := "finish"

/-- The outcome a reply's first `finish` call carries, if its arguments read. -/
def finishOf (text : String) : Option Outcome :=
  (Stored.decodeAssistant text).bind fun d => (d.2.toList.find? (·.name == finishName)).bind fun c => ((Json.parse c.args).toOption).bind parse

/-- What a run that ended without a valid `finish` says: the last words it had, whole, after a fixed lead. -/
def lead (final : Bool) : String :=
  if final then "the allowance was used and the final call made no valid finish; its last words: " else "the run ended without calling finish; its last words: "

def lastWords (final : Bool) (text : String) : String := lead final ++ text

/-- **The outcome of a run's end**, from its report payload (and whether the last call was the final one): the `finish` the reply carries, else a block that names why. Total: every end has one. -/
def ofReport (store : Array String) (final : Bool) : Payload → Outcome
  | .failure k => .blocked (ofFailure k) (failedReason k) []
  | .ref h _ =>
    let text := store.getD h ""
    match finishOf text with
    | some o => o
    | none => .blocked (if final then .budget else .noFinish) (lastWords final text) []

/-- The words of an outcome's report, led by its tag word (and kind), then the typed fields. -/
def body : Outcome → String
  | .done _ => "done"
  | .doneWithAssumptions as _ => "done with assumptions: " ++ "; ".intercalate as
  | .blocked k r _ => "blocked(" ++ k.name ++ "): " ++ r
  | .needsClarification q d _ => "needs clarification: " ++ q ++ " Default if no answer: " ++ d

/-- The report text of an outcome: bracketed. -/
def render (o : Outcome) : String := "[" ++ body o ++ "]"

/-- The journal's one outcome record. -/
def record (o : Outcome) : Entry := .record "outcome" o.toJson.compress

/-- **The run's one end**: given the report so far, the record and the report text of the outcome when this is the first end, nothing when the run already ended. -/
def finalize (cur : Option String) (o : Outcome) : Option (Entry × String) :=
  match cur with
  | some _ => none
  | none => some (record o, render o)

/-- The call ids an outcome cites that the run did not make (`known`: the provider's ids of the run's calls): a `finish` citing one is refused, naming them. -/
def unknownRefs (known : List String) (o : Outcome) : List String := (o.evidence.map (·.call)).filter (· ∉ known)

/-! ## The theorems -/

theorem decodeBody_tag {j : Json} {ev : List Evidence} {t : Tag} {o : Outcome} (h : decodeBody j ev t = some o) : o.tag = t := by
  cases t
  · simp only [decodeBody, Option.some.injEq] at h; subst h; rfl
  · simp only [decodeBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · simp only [decodeBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  · simp only [decodeBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- **The tag is read from the typed `outcome` field alone, by its table.** -/
theorem decodeRaw_tag {j : Json} {o : Outcome} (h : decodeRaw j = some o) : getS j "outcome" = some o.tag.name := by
  simp only [decodeRaw, Option.bind_eq_some_iff] at h
  obtain ⟨ev, _, s, hs, t, ht, hb⟩ := h
  have hn : t.name = s := by have := List.find?_some ht; simpa using this
  rw [hs, decodeBody_tag hb, hn]

theorem decodeBody_kind {j : Json} {ev ev' : List Evidence} {t : Tag} {k : Kind} {r : String} (h : decodeBody j ev t = some (.blocked k r ev')) :
    getS j "kind" = some k.name := by
  cases t <;> simp [decodeBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨kn, hk, k', hk', _, _, he⟩ := h
  rw [hk]
  have := Kind.name_ofName hk'
  simp_all

/-- **The kind is read from the typed `kind` field alone, by its table.** -/
theorem decodeRaw_kind {j : Json} {k : Kind} {r : String} {ev : List Evidence} (h : decodeRaw j = some (.blocked k r ev)) : getS j "kind" = some k.name := by
  simp only [decodeRaw, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, hb⟩ := h
  exact decodeBody_kind hb

/-- The journal's reader gives only well-formed outcomes. -/
theorem decode_ok {j : Json} {o : Outcome} (h : decode j = some o) : o.ok = true := by
  simp only [decode, Option.filter_eq_some_iff] at h
  exact h.2

/-- **A model's `finish` arguments give only well-formed outcomes.** -/
theorem parse_ok {j : Json} {o : Outcome} (h : parse j = some o) : o.ok = true := by
  simp only [parse, Option.filter_eq_some_iff] at h
  simpa using (Bool.and_eq_true_iff.mp h.2).1

/-- **A model cannot claim the harness's own kinds** (`badPath`, `budget`, `runFailed`, `noFinish`). -/
theorem parse_byModel {j : Json} {k : Kind} {r : String} {ev : List Evidence} (h : parse j = some (.blocked k r ev)) : k.byModel = true := by
  simp only [parse, Option.filter_eq_some_iff] at h
  simpa using (Bool.and_eq_true_iff.mp h.2).2

theorem evJson_get (ev : List Evidence) : (evJson ev).getArr? = .ok (ev.map Citation.toJson).toArray := rfl

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', _) :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_get_compat (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have key : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd hm)

theorem Evidence.ofJson_toJson (e : Evidence) : Evidence.ofJson e.toJson = some e := by
  have h0 : (Citation.toJson e).getObjVal? "call" = .ok (Json.str e.call) := mkObj_get_compat _ ["call", "span"] rfl (by decide) (by simp)
  have h1 : (Citation.toJson e).getObjVal? "span" = .ok (Json.str e.span) := mkObj_get_compat _ ["call", "span"] rfl (by decide) (by simp)
  simp [Evidence.ofJson, getS, h0, h1, Json.getStr?, Except.toOption, pure, Except.pure]

theorem evidence_roundtrip (ev : List Evidence) : (ev.map Citation.toJson).mapM Evidence.ofJson = some ev := by
  induction ev with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.mapM_cons, Evidence.ofJson_toJson, ih]; rfl

def _root_.VbmWork.Outcome.keys : Outcome → List String
  | .done _ => ["outcome", "evidence"]
  | .doneWithAssumptions _ _ => ["outcome", "assumptions", "evidence"]
  | .blocked _ _ _ => ["outcome", "kind", "reason", "evidence"]
  | .needsClarification _ _ _ => ["outcome", "question", "default", "evidence"]

theorem _root_.VbmWork.Outcome.keys_nodup (o : Outcome) : o.keys.Nodup := by cases o <;> simp [Outcome.keys]

theorem toJson_get (o : Outcome) {k : String} {v : Json} (hm : (k, v) ∈ o.fields) : o.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat o.fields o.keys (by cases o <;> rfl) o.keys_nodup hm

theorem evidenceOf_of {j : Json} {ev : List Evidence} (h : j.getObjVal? "evidence" = .ok (evJson ev)) : evidenceOf j = some ev := by
  simp only [evidenceOf, h, evJson]
  have hg : (Json.arr (ev.map Citation.toJson).toArray).getArr? = .ok (ev.map Citation.toJson).toArray := rfl
  rw [hg]
  simp only [Except.toOption]
  exact evidence_roundtrip ev

theorem evidenceOf_toJson (o : Outcome) : evidenceOf o.toJson = some o.evidence :=
  evidenceOf_of (toJson_get o (by cases o <;> simp [Outcome.fields, Outcome.evidence, VbmWork.Outcome.citations]))

theorem getS_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : getS j k = some s := by
  simp [getS, h, Json.getStr?, Except.toOption, pure, Except.pure]

theorem getL_of {j : Json} {k : String} {l : List Json} (h : j.getObjVal? k = .ok (Json.arr l.toArray)) : getL j k = some l := by
  have hg : (Json.arr l.toArray).getArr? = .ok l.toArray := rfl
  simp [getL, h, hg, Except.toOption]

theorem decodeRaw_of {j : Json} {ev : List Evidence} {t : Tag} (hev : evidenceOf j = some ev) (hs : getS j "outcome" = some t.name) :
    decodeRaw j = decodeBody j ev t := by
  simp only [decodeRaw, hev, hs, Option.bind_some, Tag.ofName_name]

theorem strs_roundtrip (as : List String) : (as.map Json.str).mapM (fun x => (Json.getStr? x).toOption) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h1 : (Json.str a).getStr?.toOption = some a := rfl
    simp [List.mapM_cons, h1, ih]

/-- **The journal reads an outcome back** exactly as written, whatever it is (no bound is checked by `decodeRaw`). -/
theorem decodeRaw_toJson (o : Outcome) : decodeRaw o.toJson = some o := by
  have hev := evidenceOf_toJson o
  cases o with
  | done ev =>
    have ho := getS_of (toJson_get (Outcome.done ev) (k := "outcome") (v := Json.str "done") (by simp [Outcome.fields]))
    rw [decodeRaw_of (t := Tag.done) hev ho]; rfl
  | doneWithAssumptions as ev =>
    have ho := getS_of (toJson_get (Outcome.doneWithAssumptions as ev) (k := "outcome") (v := Json.str "done_with_assumptions") (by simp [Outcome.fields]))
    have ha := getL_of (toJson_get (Outcome.doneWithAssumptions as ev) (k := "assumptions") (v := Json.arr (as.map Json.str).toArray) (by simp [Outcome.fields]))
    rw [decodeRaw_of (t := Tag.doneWithAssumptions) hev ho]
    simp only [decodeBody, ha, Option.bind_some, strs_roundtrip, Option.map_some]
    rfl
  | blocked k r ev =>
    have ho := getS_of (toJson_get (Outcome.blocked k r ev) (k := "outcome") (v := Json.str "blocked") (by simp [Outcome.fields]))
    have hk := getS_of (toJson_get (Outcome.blocked k r ev) (k := "kind") (v := Json.str k.name) (by simp [Outcome.fields]))
    have hr := getS_of (toJson_get (Outcome.blocked k r ev) (k := "reason") (v := Json.str r) (by simp [Outcome.fields]))
    rw [decodeRaw_of (t := Tag.blocked) hev ho]
    simp only [decodeBody, hk, hr, Option.bind_some, Kind.ofName_name, Option.map_some]
    rfl
  | needsClarification q d ev =>
    have ho := getS_of (toJson_get (Outcome.needsClarification q d ev) (k := "outcome") (v := Json.str "needs_clarification") (by simp [Outcome.fields]))
    have hq := getS_of (toJson_get (Outcome.needsClarification q d ev) (k := "question") (v := Json.str q) (by simp [Outcome.fields]))
    have hd := getS_of (toJson_get (Outcome.needsClarification q d ev) (k := "default") (v := Json.str d) (by simp [Outcome.fields]))
    rw [decodeRaw_of (t := Tag.needsClarification) hev ho]
    simp only [decodeBody, hq, hd, Option.bind_some, Option.map_some]
    rfl

theorem decode_toJson {o : Outcome} (h : o.ok = true) : decode o.toJson = some o := by
  simp [decode, decodeRaw_toJson, h]

/-- **One end.** The record is made the first time a run ends and never again. -/
theorem finalize_once (o o' : Outcome) (r : String) : finalize none o = some (record o, render o) ∧ finalize (some r) o' = none := ⟨rfl, rfl⟩

theorem unknownRefs_nil_iff (known : List String) (o : Outcome) : unknownRefs known o = [] ↔ ∀ e ∈ o.evidence, e.call ∈ known := by
  simp [unknownRefs, List.filter_eq_nil_iff]

/-- A `finish` read from a reply is well-formed and claims only the model's kinds. -/
theorem finishOf_ok {t : String} {o : Outcome} (h : finishOf t = some o) : o.ok = true := by
  simp only [finishOf, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, c, _, j, _, hp⟩ := h
  exact parse_ok hp

theorem finishOf_byModel {t : String} {k : Kind} {r : String} {ev : List Evidence} (h : finishOf t = some (.blocked k r ev)) : k.byModel = true := by
  simp only [finishOf, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, c, _, j, _, hp⟩ := h
  exact parse_byModel hp

theorem failedReason_ok (k : FailureKind) : fullOk (failedReason k) = true := by
  unfold failedReason fullOk
  split
  · decide +kernel
  · have h : 0 < "the run failed: ".length := by decide
    simp only [String.length_append, decide_eq_true_eq]; omega

theorem lead_len (b : Bool) : 0 < (lead b).length := by cases b <;> decide

theorem lastWords_ok (final : Bool) (text : String) : fullOk (lastWords final text) = true := by
  have hl := lead_len final
  simp only [fullOk, lastWords, String.length_append, decide_eq_true_eq]
  omega

/-- **Every end is a well-formed outcome.** -/
theorem ofReport_ok (store : Array String) (final : Bool) (p : Payload) : (ofReport store final p).ok = true := by
  cases p with
  | failure k => simp [ofReport, Outcome.ok, failedReason_ok, VbmWork.citationsOk]
  | ref h n =>
    simp only [ofReport]
    cases hf : finishOf (store.getD h "") with
    | some o => exact finishOf_ok hf
    | none => simp [Outcome.ok, lastWords_ok, VbmWork.citationsOk]

/-- **A reply that carries a valid `finish` ends the run in that outcome.** -/
theorem ofReport_finish {store : Array String} {final : Bool} {h n : Nat} {o : Outcome} (hf : finishOf (store.getD h "") = some o) :
    ofReport store final (.ref h n) = o := by
  simp only [ofReport, hf]

/-- **A cut-off is forced to end in one.** The final call's end is the model's own typed outcome, or `blocked(budget)` carrying its last words: never an untyped paragraph. -/
theorem ofReport_final (store : Array String) (h n : Nat) :
    ofReport store true (.ref h n) = (finishOf (store.getD h "")).getD (.blocked .budget (lastWords true (store.getD h "")) []) := by
  simp only [ofReport]
  cases finishOf (store.getD h "") <;> rfl

/-- A spent allowance is the end `blocked(budget)`. -/
theorem ofReport_budget (store : Array String) (final : Bool) : ofReport store final (.failure .budgetExhausted) = .blocked .budget (failedReason .budgetExhausted) [] := rfl

/-- A reply without a valid `finish` that is not the final call is `blocked(noFinish)`. -/
theorem ofReport_nofinish {store : Array String} {h n : Nat} (hf : finishOf (store.getD h "") = none) :
    ofReport store false (.ref h n) = .blocked .noFinish (lastWords false (store.getD h "")) [] := by
  simp only [ofReport, hf]
  rfl

/-- The report text names the typed fields: the reason, the question and the default. -/
theorem render_mentions_blocked (k : Kind) (r : String) (ev : List Evidence) : ∃ a b : String, render (.blocked k r ev) = a ++ r ++ b :=
  ⟨"[" ++ "blocked(" ++ k.name ++ "): ", "]", by simp only [render, body, String.append_assoc]⟩

theorem render_mentions_question (q d : String) (ev : List Evidence) :
    (∃ a b : String, render (.needsClarification q d ev) = a ++ q ++ b) ∧ ∃ a b : String, render (.needsClarification q d ev) = a ++ d ++ b :=
  ⟨⟨"[" ++ "needs clarification: ", " Default if no answer: " ++ d ++ "]", by simp only [render, body, String.append_assoc]⟩,
   ⟨"[" ++ "needs clarification: " ++ q ++ " Default if no answer: ", "]", by simp only [render, body, String.append_assoc]⟩⟩

/-- Every report text is bracketed. -/
theorem render_bracketed (o : Outcome) : ∃ body : String, render o = "[" ++ body ++ "]" := ⟨_, rfl⟩

/-! ## What the harness itself authors, and how the contract is switched on -/

/-- The outcome of a run ended at its first write to a read-only path (`Feasibility.writeBlock` on the strike's structure): `blocked(readOnlyPath)`, its reason the plain words and the paths. -/
def writeStopOutcome (ro : List String) (work : String) (error : Option String) (outs : List String) : Option Outcome :=
  match Feasibility.writeBlock ro work error outs with
  | [] => none
  | bs => some (.blocked .readOnlyPath (Refusal.writeStopReason ++ " Paths: " ++ ", ".intercalate (bs.map (·.path))) [])

/-- **A stop is only for a refused read-only write, and it is a well-formed `blocked(readOnlyPath)`.** -/
theorem writeStopOutcome_some {ro : List String} {work : String} {error : Option String} {outs : List String} {o : Outcome}
    (h : writeStopOutcome ro work error outs = some o) :
    Feasibility.writeBlock ro work error outs ≠ [] ∧ o.ok = true ∧ ∃ r, o = .blocked .readOnlyPath r [] := by
  unfold writeStopOutcome at h
  cases hb : Feasibility.writeBlock ro work error outs with
  | nil => simp [hb] at h
  | cons x xs =>
    simp only [hb, Option.some.injEq] at h
    subst h
    refine ⟨by simp, ?_, _, rfl⟩
    have hl : 0 < (Refusal.writeStopReason ++ " Paths: " ++ ", ".intercalate ((x :: xs).map (·.path))).length := by
      simp only [String.length_append]
      have : 0 < Refusal.writeStopReason.length := by decide +kernel
      omega
    simp only [Outcome.ok, fullOk, VbmWork.citationsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_nil, and_true]
    exact hl

theorem writeStopOutcome_none {ro : List String} {work : String} {error : Option String} {outs : List String}
    (h : Feasibility.writeBlock ro work error outs = []) : writeStopOutcome ro work error outs = none := by
  simp [writeStopOutcome, h]

/-- **The contract is on** for every solo coder (a crew or validator; a reviewer ends in its own report): then the profile has a
finish tool and the final call keeps its tools. -/
def enabled (solo : Bool) : Bool := solo

theorem enabled_iff (solo : Bool) : enabled solo = true ↔ solo = true := Iff.rfl

/-- What the crew's system text adds under the contract (after the preamble that says to answer in plain text): the run ends by calling `finish`, and the work is the edit. -/
def preambleNote : String :=
  "OUTCOME CONTRACT. You end the run by calling the `finish` tool with one outcome (done, done_with_assumptions, blocked or needs_clarification), never by answering in plain text: plain text does not end it. " ++
  "The edit is the work: make it early, check it, then finish. If the task cannot be done (a path you may not write, a missing input, a contradiction) say so with `finish(blocked)` at once; do not keep probing. " ++
  "If the allowance runs out, your last call still has the python tool: make your best edit and finish. " ++
  "Evidence is optional: omit it unless a tool result proves a claim; if you cite one, `call` is the id of that tool call's result, never the tool's name, and an unknown id refuses the finish.\n\n"

/-- The crew's system text under the switch: the contract's note when on, nothing when off (so the system text of a run with the contract off is byte for byte as before). -/
def sysNote (on : Bool) : String := if on then preambleNote else ""

theorem sysNote_off : sysNote false = "" := rfl

/-- **The tools of a run under the switch**: `finish` is the last tool, after the others (so no tool's number changes); with the switch off the list is exactly the others. -/
def toolsFor {α : Type} (on : Bool) (base : List α) (fin : α) : List α := if on then base ++ [fin] else base

theorem toolsFor_off {α : Type} (base : List α) (fin : α) : toolsFor false base fin = base := rfl

theorem toolsFor_on {α : Type} (base : List α) (fin : α) : toolsFor true base fin = base ++ [fin] := rfl

/-- The number of the finish tool in a profile (0: none) and how many tools the profile has, from the others' count. -/
def finishSlot (on : Bool) (nBase : Nat) : Nat := if on then nBase + 1 else 0

def toolCount (on : Bool) (nBase : Nat) : Nat := if on then nBase + 1 else nBase

/-- With the switch on the finish tool is the last tool; off there is none. -/
theorem finishSlot_last (nBase : Nat) : finishSlot true nBase = toolCount true nBase ∧ finishSlot false nBase = 0 ∧ toolCount false nBase = nBase := ⟨rfl, rfl, rfl⟩

/-- The kinds the `finish` tool offers a model: exactly `Kind.byModel`. -/
def modelKinds : List Kind := Kind.all.filter Kind.byModel

theorem mem_modelKinds (k : Kind) : k ∈ modelKinds ↔ k.byModel = true := by
  simp [modelKinds, Kind.mem_all]

/-- What `finish` does when called: it runs (and ends the run) iff its arguments read as an outcome and cite only calls the run made; else the model is told which, and goes on. -/
def finishRun (known : List String) (args : String) : Bool × String :=
  match (Json.parse args).toOption.bind parse with
  | none => (false, "[finish refused: the arguments do not fit the outcome. Give outcome (done, done_with_assumptions, blocked or needs_clarification) and the fields it needs.]")
  | some o =>
    match unknownRefs known o with
    | [] => (true, "[outcome recorded: " ++ o.tag.name ++ "]")
    | us => (false, "[finish refused: you cite calls this run did not make: " ++ ", ".intercalate us ++ ". Cite the ids of your own tool calls, or none.]")

theorem finishRun_ok_iff (known : List String) (args : String) :
    (finishRun known args).1 = true ↔ ∃ o, (Json.parse args).toOption.bind parse = some o ∧ unknownRefs known o = [] := by
  unfold finishRun
  cases h : (Json.parse args).toOption.bind parse with
  | none => simp
  | some o =>
    cases hu : unknownRefs known o <;> simp [hu]

/-- The tool's declaration: its enumerations are the spec's tables, so they cannot drift from what `parse` reads. -/
def schema : Json :=
  let str (d : String) : Json := Json.mkObj [("type", "string"), ("description", d)]
  let strs (d : String) : Json := Json.mkObj [("type", "array"), ("description", d), ("items", Json.mkObj [("type", "string")])]
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", finishName),
    ("description", "End the run with your outcome. Call it once, last (it may follow your final edit in the same reply). done: the work is complete. done_with_assumptions: complete, and you list every assumption, including what you saw that is out of scope. " ++
      "blocked: you cannot do it; give the kind and why. needs_clarification: the answer would change the work and no safe default exists; ask, and say what you would do if no one answers. Evidence is OPTIONAL: leave it out unless a tool result proves a claim."),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj [
        ("outcome", Json.mkObj [("type", "string"), ("enum", Json.arr (Tag.all.map fun t => Json.str t.name).toArray)]),
        ("assumptions", strs "done_with_assumptions: each assumption, one sentence"),
        ("kind", Json.mkObj [("type", "string"), ("enum", Json.arr (modelKinds.map fun k => Json.str k.name).toArray)]),
        ("reason", str "blocked: why, in plain words"),
        ("question", str "needs_clarification: the question"),
        ("default", str "needs_clarification: what you would do if no one answers"),
        ("evidence", Json.mkObj [("type", "array"), ("description", "OPTIONAL: omit it unless a tool result proves a claim. Each entry cites one of your tool calls by the ID of its result, an opaque string, never by the name of the tool (not \"python\"); an unknown id refuses the finish."), ("items", Json.mkObj [("type", "object"),
          ("properties", Json.mkObj [("call", str "the id of the result of one of your tool calls, not the tool's name"), ("span", str "a quote from its result (optional)")]), ("required", Json.arr #["call"])])])]),
      ("required", Json.arr #["outcome"])])])]

/-! ## `--recover` reads the outcome -/

/-- The outcome a journal ended with: the first `outcome` record that reads (a run records one). -/
def outcomeOf (es : List Entry) : Option Outcome :=
  es.findSome? fun
    | .record "outcome" j => (Json.parse j).toOption.bind decode
    | _ => none

/-- **A journal that holds its run's outcome is read back as it was written.** -/
theorem outcomeOf_record (o : Outcome) (h : o.ok = true) (hp : Json.parse o.toJson.compress = .ok o.toJson) (es : List Entry) :
    outcomeOf (record o :: es) = some o := by
  have hd := decode_toJson h
  simp only [outcomeOf, record, List.findSome?_cons, hp]
  simp [Except.toOption, hd]

/-- What `--recover` says of a run that already ended: it is not resumed and no model is called. -/
def recoverEnded (journal : String) (o : Outcome) : String :=
  "[recover] the run in " ++ journal ++ " already ended: " ++ render o ++ " It is not resumed; no model call was made."

/-- The exit code: 0 for a run that did its work (`done`, `done_with_assumptions`), 1 for one that did not (`blocked`, `needs_clarification`). -/
def exitOf : Outcome → Nat
  | .done _ | .doneWithAssumptions _ _ => 0
  | .blocked _ _ _ | .needsClarification _ _ _ => 1

theorem recoverEnded_mentions (j : String) (o : Outcome) : (∃ a b : String, recoverEnded j o = a ++ render o ++ b) :=
  ⟨"[recover] the run in " ++ j ++ " already ended: ", " It is not resumed; no model call was made.", by simp [recoverEnded, String.append_assoc]⟩


/-! ## A plain-text end under the contract: one reminder, then the end (the decided rule)

Under the contract a run ends by calling `finish`. A model that ends its turn with a paragraph instead is a watched failure: it happened twice in real
pool runs (the work done, checked, and left unlanded because the run ended `blocked(noFinish)`). The rule is a pure function of **typed facts only**: the
contract's switch (the `on` the driver passes, derived from `enabled`), the state of the reminder (`Reminders`: none given yet, or one), and the reply's own
typed facts (`EndFacts`: the request offered the profile's tools, its call list was empty, the provider did not cut it off, it was not the final call, the
run had not ended). Not one word the model wrote is read. With the contract on and no reminder given, a plain end is `remind`: the harness gives one
reminder message and the run goes on. With the one reminder already given it is the end, `blocked(noFinish)`, as before. With the contract off nothing
changes: the end is today's (the run ends, no reminder). At most one reminder is ever given (`Reminders.give` only goes from `none` to `one`; the
journal's `remindersOf` keeps it to one per run). A reply that had a tool call is not this rule's business at all: the machine's own rules apply
(`Turn.endsRun`; a refused `finish` is answered and the model tries again). -/

/-- The state of the no-finish reminder: none given yet, or the one the harness gave. -/
inductive Reminders where
  | none | one
  deriving DecidableEq, Repr

/-- What a no-tool-call end under the contract becomes: the reminder is given and the run goes on, or the run ends `blocked(noFinish)`. -/
inductive NoFinish where
  | remind | endRun
  deriving DecidableEq, Repr

/-- **What a no-tool-call end is.** Off, today's answer (the run ends, `endRun`). On, at most one reminder: `remind` while none was given, `endRun` once
one was. -/
def noFinishStep (on : Bool) : Reminders → NoFinish
  | .none => if on then .remind else .endRun
  | .one => .endRun

/-- Giving the reminder: the count only ever goes from none to one. -/
def Reminders.give : Reminders → Reminders
  | .none => .one
  | .one => .one

/-- The end a step does not make, and the block it makes: `remind` records no outcome at all (no record, no report); `endRun` is the block whose kind is
the harness's own `noFinish` and whose reason is the reply's own last words, which `ofReport` fills from the store. -/
def endedOutcome : NoFinish → Option (Kind × String)
  | .remind => none
  | .endRun => some (.noFinish, "")

/-- The reminder the harness appends, as one string: the contract's own data. It is delivered ahead of the reply as a steer from the agent's own
commissioner (`reminderEvents`), so the machine's own step buffers it and `agentStep` delivers it into the history at the next turn boundary: the appended
history is the agent's own, a cache-coherent extension of what it was shown. -/
def reminderText : String :=
  "The run is not over until you call `finish`: plain text does not end it. Call `finish` now with your outcome (done if the work is complete), and say nothing else needs doing."

/-- The words of a reminder: the one message, bracketed as the harness's other notices are. -/
def reminderMessage : String := "[" ++ reminderText ++ "]"

/-- The kind of the record a given reminder leaves in the journal (`Entry.record`): a run's journal shows that the harness reminded the model once. It is
a record of its own, never the run's `outcome` record, which `finalize` writes once. -/
def reminderKind : String := "reminder"

/-- The record a given reminder writes: the kind and the message the model was shown. -/
def reminderRecord : Entry := .record reminderKind reminderMessage

/-- The words printed when the reminder is given, so an operator reading the log sees the harness act. -/
def reminderSay : String := "[core] the reply had no tool call: one reminder is given, and the run goes on"

/-- **The turn's typed fact**: a reply made **no tool call** iff its call list is empty. Nothing about its text is read by what the rule decides on
(the reply's words are only ever carried, whole, into a `blocked(noFinish)` reason by the existing `ofReport`). -/
def noCall (calls : List ToolCall) : Bool := calls.isEmpty

/-- **The typed facts of one reply's end** — the only things the reminder rule reads: whether the request offered the profile's tools (`own`: the negation
of `Reply.toolsOffK`, so a compaction request does not), whether the turn made **no tool call** (`noCall`, from its call list), whether the provider cut
the reply off (`truncated`: the machine already steers the agent then, `Reply.cutNote`), whether it was the final call (`final`: no call is left to remind
into, so its end is the budget's as decided, `ofReport_final`), and whether the run had already ended (`ended`: its report is set, `HostDrive.firstReport`,
and there is no next call for a reminder to go into). -/
structure EndFacts where
  own : Bool
  noCall : Bool
  truncated : Bool := false
  final : Bool := false
  ended : Bool := false
  deriving DecidableEq, Repr

/-- The end the reminder rule is about: the model's own turn, with no tool call, not cut off, not the final call, on a run that has not ended. -/
def EndFacts.plain (f : EndFacts) : Bool := !f.ended && f.own && f.noCall && !f.truncated && !f.final

/-- **The rule for one reply, as the machine applies it**: on a plain end (`EndFacts.plain`), the decision of `noFinishStep` — the reminder is given
(`r.give`, once) or the run ends. Any other end gives nothing. Not one word of the reply is read. -/
def reminderDecision (on : Bool) (r : Reminders) (f : EndFacts) : Option Reminders :=
  if f.plain then (if noFinishStep on r = .remind then some r.give else none) else none

/-- **The events a reply becomes, with the reminder**: the reminder is delivered **ahead of** the reply, as a steer from the agent's own commissioner
(`who`, the sender the machine's own recovery steers use, `Turn.injectAll`: `⟨a.parent, x⟩`), exactly as the cut-off note is (`Reply.replyEvents`). The
machine's own step buffers it before the reply is applied, so the reply ends a turn with a steer waiting from the commissioner, and the agent's rule
(`Agent.wouldStop`: it does not stop while a steer is pending) issues the next call. Nothing at all when no reminder is due. -/
def reminderEvents (who : ActorId) (rem : Option Payload) (reply : LungSpec.System.SEvent) : List LungSpec.System.SEvent :=
  match rem with
  | some (.ref h n) => [.deliver .owner ⟨who, .ref h n⟩, reply]
  | _ => [reply]

/-- **The reminder state a journal holds**: a run that already recorded its one reminder is `one` (its record is `reminderRecord`, whose kind is not the
run's end), whatever else the journal holds. With it the rule says `endRun` (`no_second_reminder`), so "at most one reminder" is a property of the RUN, not
of one process: a `--recover` or a `--continue` that seeds the state from this function gives no second one. What is **not** proved here: that the driver
seeds it (`Lung.CoreMain.recover` and `continueSession` call `remindersOf` on the journal they read; `scripts/test_outcome.sh` R7 checks it at the
boundary). -/
def remindersOf : List Entry → Reminders
  | [] => .none
  | .record k _ :: es => if k == reminderKind then .one else remindersOf es
  | _ :: es => remindersOf es

/-! ### The theorems -/

/-- **(a) With the contract on and no reminder given, a no-tool-call end is `remind` and never ends the run.** -/
theorem remind_when_none : noFinishStep true .none = .remind := rfl

theorem remind_never_ends : noFinishStep true .none ≠ .endRun := by decide

/-- The step that reminds records no outcome: the run has not ended. -/
theorem remind_no_outcome : endedOutcome (noFinishStep true .none) = none := rfl

/-- **(b) With one reminder already given, a no-tool-call end is `blocked(noFinish)`.** -/
theorem end_when_one : noFinishStep true .one = .endRun := rfl

/-- The kind of that end is the harness's own `noFinish` (not one a model may claim: `parse_byModel`), and its reason is the reply's own last words,
which `ofReport` fills from the store (`ofReport_nofinish`): the pair here is the kind and the empty placeholder. -/
theorem end_when_one_blocks : endedOutcome (noFinishStep true .one) = some (.noFinish, "") := rfl

/-- **(c) A valid `finish` ends the run whatever the reminder state.** A reply that carries a `finish` call is *not* a no-tool-call end (its call list is
not empty, its `noCall` is false), so the reminder rule answers `none` for it, on either reminder state and either switch — it can neither delay nor alter
the end — and the run's end is the outcome the `finish` carries, `done` included, on the final call and on an ordinary one. -/
theorem valid_finish_ends (store : Array String) (h n : Nat) (ev : List Evidence) (hf : finishOf (store.getD h "") = some (.done ev))
    (on : Bool) (r : Reminders) :
    ofReport store true (.ref h n) = .done ev ∧ ofReport store false (.ref h n) = .done ev ∧
      reminderDecision on r { own := true, noCall := false } = none :=
  ⟨ofReport_finish hf, ofReport_finish hf, by
    unfold reminderDecision
    simp [EndFacts.plain]⟩

/-- **(d) With the contract off the result is today's**: a no-tool-call end is the end, on either reminder state, and no reminder is given (so the
history the model is shown is untouched, byte for byte). -/
theorem off_ends_today (r : Reminders) : noFinishStep false r = .endRun := by cases r <;> rfl

theorem off_ends_outcome (r : Reminders) : endedOutcome (noFinishStep false r) = some (.noFinish, "") := by cases r <;> rfl

/-- **(e) At most one reminder is ever given**: the count only goes from none to one, and stays one. -/
theorem Reminders.give_once (r : Reminders) : r.give = .one := by cases r <;> rfl

theorem give_idempotent : Reminders.none.give.give = Reminders.none.give := rfl

/-- A `remind` never happens twice: after the one reminder the step is the end. -/
theorem remind_at_most_once (r : Reminders) (h : noFinishStep true r = .remind) : r = .none := by
  cases r with
  | none => rfl
  | one => exact absurd h (by decide)

/-- **The record a reminder writes never becomes the run's end**: its kind is not `"outcome"`, and `outcomeOf` reads only those, so a journal that holds it
(first, as a run's reminder is) reads back the same end as one without it. -/
theorem reminderRecord_kind : reminderKind ≠ "outcome" := by unfold reminderKind; decide

theorem reminder_not_an_end (es : List Entry) : outcomeOf (reminderRecord :: es) = outcomeOf es := by
  unfold reminderRecord reminderKind
  simp [outcomeOf]

/-- **A journal that holds the reminder says the reminder was given.** -/
theorem remindersOf_given (es : List Entry) : remindersOf (reminderRecord :: es) = .one := by
  unfold reminderRecord reminderKind
  show (if ("reminder" == "reminder") = true then Reminders.one else remindersOf es) = Reminders.one
  simp

theorem remindersOf_nil : remindersOf [] = .none := rfl

/-- **No second reminder from a journal that holds one**: the state `remindersOf` gives back is `one` once the record is in it, and with that state the
rule says `none` for every fact and either switch. (That a resumed run *seeds* the state from the journal is the driver's, `Lung.CoreMain`; R7 of
`scripts/test_outcome.sh` checks it at the boundary.) -/
theorem no_second_reminder (es : List Entry) (on : Bool) (f : EndFacts) : reminderDecision on (remindersOf (reminderRecord :: es)) f = none := by
  rw [remindersOf_given]
  unfold reminderDecision
  have hone : noFinishStep on Reminders.one = NoFinish.endRun := by cases on <;> rfl
  have hne : NoFinish.endRun ≠ NoFinish.remind := by decide
  rw [hone, ite_eq_right hne]
  by_cases hp : f.plain = true <;> simp [hp]

/-- **A reminder is given exactly when the rule says `remind`, and the count moves from none to one** (`r.give` is `one` whatever `r` was, so no state a
reminder leaves can produce another). -/
theorem reminderDecision_some {on : Bool} {r : Reminders} {f : EndFacts} {r' : Reminders}
    (h : reminderDecision on r f = some r') : r' = r.give ∧ noFinishStep on r = .remind := by
  unfold reminderDecision at h
  by_cases hp : f.plain = true
  · simp only [hp, ite_true] at h
    by_cases hd : noFinishStep on r = NoFinish.remind
    · simp only [hd, ite_true, Option.some.injEq] at h
      exact ⟨h.symm, hd⟩
    · have hd' : (if noFinishStep on r = NoFinish.remind then some r.give else none) = none := by
        rw [ite_eq_right hd]
      rw [hd'] at h
      simp at h
  · have hp' : (if f.plain = true then (if noFinishStep on r = NoFinish.remind then some r.give else none) else none) = none := by
      rw [ite_eq_right hp]
    rw [hp'] at h
    simp at h

/-- **Nothing is given unless the rule reminds**: the end was not a plain one (`f.plain = false`: not the agent's own request, a tool call, cut off, the
final call, or a run that had already ended), or the decision is `endRun` (the one reminder already given, or the contract off). -/
theorem reminderDecision_none {on : Bool} {r : Reminders} {f : EndFacts} (h : reminderDecision on r f = none) :
    f.plain = false ∨ noFinishStep on r = .endRun := by
  unfold reminderDecision at h
  by_cases hp : f.plain = true
  · simp only [hp, ite_true] at h
    by_cases hd : noFinishStep on r = NoFinish.remind
    · rw [hd] at h; simp at h
    · exact Or.inr (by
        cases hk : noFinishStep on r with
        | remind => exact absurd hk hd
        | endRun => rfl)
  · exact Or.inl (by simpa using hp)

/-- **Off, nothing is ever given**: with the contract off the decision is `none` for every reminder state and every set of facts, so no reminder record
is written and no message is stored, and `reminderEvents` yields exactly the reply alone (`reminderEvents_none`): the run ends as it always did. -/
theorem reminderDecision_off (r : Reminders) (f : EndFacts) : reminderDecision false r f = none := by
  unfold reminderDecision
  rw [off_ends_today]
  by_cases hp : f.plain = true
  · rw [ite_eq_left hp]
    rw [ite_eq_right (show NoFinish.endRun ≠ NoFinish.remind by decide)]
  · rw [ite_eq_right hp]

/-- The event the rule is about: a reply with an empty call list. -/
theorem noCall_nil : noCall [] = true := rfl

/-- A reply that called a tool is not this event: the machine's own rules apply to it (`Turn.endsRun`). -/
theorem noCall_cons {c : ToolCall} {cs : List ToolCall} : noCall (c :: cs) = false := rfl

theorem reminderEvents_none (who : ActorId) (reply : LungSpec.System.SEvent) : reminderEvents who none reply = [reply] := rfl

theorem reminderEvents_failure (who : ActorId) (k : FailureKind) (reply : LungSpec.System.SEvent) :
    reminderEvents who (some (.failure k)) reply = [reply] := rfl

/-- **A reminder comes first and the reply last**: the reminder is the event before the reply (so the machine buffers it as a steer before the reply is
applied), its sender is the commissioner (`who`), and the last event of the pair is still the reply (`getLast?`), so the reply is the one applied. -/
theorem reminderEvents_shape (who h n : Nat) (reply : LungSpec.System.SEvent) :
    reminderEvents who (some (.ref h n)) reply = [.deliver .owner ⟨who, .ref h n⟩, reply] ∧
      (reminderEvents who (some (.ref h n)) reply).getLast? = some reply :=
  ⟨rfl, rfl⟩

/-- **A reminder is a steer from the commissioner and nothing else**: the list is exactly the delivery and then the reply, in that order (no third
event, nothing else the machine would read). -/
theorem reminderEvents_steer (who h n : Nat) (reply : LungSpec.System.SEvent) :
    reminderEvents who (some (.ref h n)) reply = [.deliver .owner ⟨who, .ref h n⟩, reply] := rfl

/-- `plain` is false on a reply that called a tool, one that was cut off, one that was the final call, one on a run that had ended, and one that was not
the agent's own request. -/
theorem plain_false : (EndFacts.plain { own := true, noCall := false } = false) ∧
    (EndFacts.plain { own := true, noCall := true, truncated := true } = false) ∧
    (EndFacts.plain { own := true, noCall := true, final := true } = false) ∧
    (EndFacts.plain { own := true, noCall := true, ended := true } = false) ∧
    (EndFacts.plain { own := false, noCall := true } = false) := by decide

/-! ### The witnesses (the hypotheses can be met, and the two sides of the switch are not the same function) -/

/-- The reminder's words are non-empty: appending it is a message, and an empty one would be no reminder at all. -/
theorem reminderMessage_ne_nil : reminderMessage ≠ "" := by
  unfold reminderMessage reminderText
  decide +kernel

/-- One state of the rule and all three answers: on with no reminder it is `remind`, off on the same state it is the end, and on with the one reminder
given it is the end. The two sides of the switch differ, so neither branch is vacuous. -/
theorem witness_remind_differs : noFinishStep true .none = .remind ∧ noFinishStep false .none = .endRun ∧ noFinishStep true .one = .endRun :=
  ⟨rfl, rfl, rfl⟩

/-- A witnessed turn of the rule: the first no-tool-call end reminds (no outcome is recorded), the second ends `blocked(noFinish)`. -/
theorem witness_one_reminder : noFinishStep true Reminders.none = .remind ∧ noFinishStep true Reminders.none.give = .endRun ∧
    endedOutcome (noFinishStep true Reminders.none) = none ∧ endedOutcome (noFinishStep true Reminders.none.give) = some (.noFinish, "") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Witness: the event happens.** An empty call list is a reply that made no tool call, and a one-call list is not: `noCall [] = true` and
`noCall [c] = false`, so the rule's `no-tool-call` side is inhabited and not a description of nothing. -/
theorem witness_no_call : noCall [] = true ∧ noCall [⟨0, 0, 0⟩] = false := ⟨rfl, rfl⟩

/-- **Witnesses of the decision**: the first plain end under the contract reminds and the run goes on; the second (the one reminder given) gives
nothing; a reply that called a tool, one that was cut off, the final call, one on a run that had already ended, and one that was not the agent's own
request give nothing; and with the contract off nothing is given, whatever else is the case. -/
theorem witness_decision :
    reminderDecision true .none { own := true, noCall := true } = some .one ∧
      reminderDecision true .one { own := true, noCall := true } = none ∧
      reminderDecision true .none { own := true, noCall := false } = none ∧
      reminderDecision true .none { own := true, noCall := true, truncated := true } = none ∧
      reminderDecision true .none { own := true, noCall := true, final := true } = none ∧
      reminderDecision true .none { own := true, noCall := true, ended := true } = none ∧
      reminderDecision true .none { own := false, noCall := true } = none ∧
      reminderDecision false .none { own := true, noCall := true } = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Witness: a real reply that ends in words.** The mock's own paragraph (`scripts/test_outcome.sh` R1: "The work is complete and checked.") has an empty
call list, and the machine reads nothing in its text: it does not even begin as the assistant envelope (`Stored.decodeAssistant`'s guard, whose first
pattern is checked here), so its words are carried whole into the end's reason, never parsed. -/
theorem witness_plain_reply : noCall [] = true ∧
    (("The work is complete and checked." : String).startsWith "{\"lung\":\"asst\"" = false) := by
  refine ⟨rfl, ?_⟩
  rw [String.startsWith_string_eq_false_iff]
  decide


/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

private def wDone : Outcome := .done [⟨"c1", "s1"⟩]
private def wAssump : Outcome := .doneWithAssumptions ["a1"] [⟨"c1", "s1"⟩]
private def wBlockedModel : Outcome := .blocked .missingInput "no input" []
private def wBlockedHarness : Outcome := .blocked .budget "spent" []
private def wClarify : Outcome := .needsClarification "q?" "d" []

example : Evidence.ofJson (VbmWork.Citation.toJson ⟨"c1", "s1"⟩) = some ⟨"c1", "s1"⟩ := by decide +kernel
example : wDone.evidence = [⟨"c1", "s1"⟩] := by decide +kernel

/-- Non-vacuity for `decodeBody_tag`, `decodeRaw_tag`, `decodeBody_kind`, `decodeRaw_kind`,
`decode_ok`, `parse_ok`, `parse_byModel`, `decode_toJson`, `toJson_get`, `evidenceOf_of`,
`getS_of`, `getL_of`, and `decodeRaw_of`. -/
example :
    decodeBody wDone.toJson wDone.evidence .done = some wDone ∧
    wDone.tag = .done ∧
    decodeRaw wDone.toJson = some wDone ∧
    getS wDone.toJson "outcome" = some wDone.tag.name ∧
    decodeBody wBlockedModel.toJson [] .blocked = some wBlockedModel ∧
    getS wBlockedModel.toJson "kind" = some Kind.missingInput.name ∧
    decode wBlockedHarness.toJson = some wBlockedHarness ∧
    wBlockedHarness.ok = true ∧
    parse wBlockedModel.toJson = some wBlockedModel ∧
    Kind.missingInput.byModel = true ∧
    wBlockedModel.ok = true ∧
    decode wDone.toJson = some wDone ∧
    wAssump.toJson.getObjVal? "outcome" = .ok (Json.str "done_with_assumptions") ∧
    evidenceOf wDone.toJson = some wDone.evidence ∧
    getL wAssump.toJson "assumptions" = some [Json.str "a1"] ∧
    decodeRaw wClarify.toJson = decodeBody wClarify.toJson [] .needsClarification := by
  have hd : decodeRaw wDone.toJson = some wDone := decodeRaw_toJson wDone
  have hbm : decodeRaw wBlockedModel.toJson = some wBlockedModel := decodeRaw_toJson wBlockedModel
  have hbh : decode wBlockedHarness.toJson = some wBlockedHarness := decode_toJson (by decide)
  have hpm : parse wBlockedModel.toJson = some wBlockedModel := by
    simp [parse, hbm]; decide
  have hdt : decode wDone.toJson = some wDone := decode_toJson (by decide)
  have hbd : decodeBody wDone.toJson wDone.evidence .done = some wDone := by
    have h1 := decodeRaw_of (t := .done) (evidenceOf_toJson wDone) (getS_of (toJson_get wDone (k := "outcome") (v := "done") (by simp [Outcome.fields, wDone])))
    rw [← h1]; exact hd
  have hbb : decodeBody wBlockedModel.toJson [] .blocked = some wBlockedModel := by
    have h1 := decodeRaw_of (t := .blocked) (evidenceOf_toJson wBlockedModel) (getS_of (toJson_get wBlockedModel (k := "outcome") (v := "blocked") (by simp [Outcome.fields, wBlockedModel])))
    simpa [wBlockedModel, Outcome.evidence, VbmWork.Outcome.citations] using h1.symm.trans hbm
  exact ⟨hbd, decodeBody_tag hbd, hd, decodeRaw_tag hd, hbb, decodeRaw_kind hbm, hbh, decode_ok hbh,
    hpm, parse_byModel hpm, parse_ok hpm, hdt,
    toJson_get wAssump (k := "outcome") (v := "done_with_assumptions") (by simp [Outcome.fields, wAssump]),
    evidenceOf_of (toJson_get wDone (k := "evidence") (v := evJson wDone.evidence) (by simp [Outcome.fields, wDone, Outcome.evidence, VbmWork.Outcome.citations])),
    getL_of (toJson_get wAssump (k := "assumptions") (v := Json.arr #[Json.str "a1"]) (by simp [Outcome.fields, wAssump])),
    decodeRaw_of (t := .needsClarification) (evidenceOf_toJson wClarify) (getS_of (toJson_get wClarify (k := "outcome") (v := "needs_clarification") (by simp [Outcome.fields, wClarify])))⟩

/-- Non-vacuity for `finishOf_ok`, `finishOf_byModel`, `ofReport_finish`, `ofReport_nofinish`,
`valid_finish_ends`, and `outcomeOf_record` (parameterized by the opaque `Json.parse` / `finishOf` boundary). -/
example (hfDone : finishOf (#["fin"].getD 0 "") = some wDone)
    (hfBlocked : finishOf "fin-blocked" = some wBlockedModel)
    (hfNone : finishOf (#["plain"].getD 0 "") = none)
    (hp : Json.parse wDone.toJson.compress = .ok wDone.toJson) :
    wDone.ok = true ∧
    Kind.missingInput.byModel = true ∧
    ofReport #["fin"] false (.ref 0 1) = wDone ∧
    ofReport #["plain"] false (.ref 0 1) = .blocked .noFinish (lastWords false "plain") [] ∧
    (ofReport #["fin"] true (.ref 0 1) = .done [⟨"c1", "s1"⟩] ∧
      ofReport #["fin"] false (.ref 0 1) = .done [⟨"c1", "s1"⟩] ∧
      reminderDecision true .none { own := true, noCall := false } = none) ∧
    outcomeOf [record wDone] = some wDone :=
  ⟨finishOf_ok hfDone,
   finishOf_byModel hfBlocked,
   ofReport_finish hfDone,
   ofReport_nofinish hfNone,
   valid_finish_ends #["fin"] 0 1 [⟨"c1", "s1"⟩] hfDone true .none,
   outcomeOf_record wDone (by decide) hp []⟩

/-- Non-vacuity for `writeStopOutcome_some` and `writeStopOutcome_none`. -/
example (err : String) (hs : writeStopOutcome ["ro/a.txt"] "" (some err) [] =
      some (.blocked .readOnlyPath (Refusal.writeStopReason ++ " Paths: ro/a.txt") [])) :
    Feasibility.writeBlock ["ro/a.txt"] "" (some err) [] ≠ [] ∧
    (Outcome.blocked .readOnlyPath (Refusal.writeStopReason ++ " Paths: ro/a.txt") []).ok = true ∧
    Feasibility.writeBlock ["ro/a.txt"] "" none [] = [] ∧
    writeStopOutcome ["ro/a.txt"] "" none [] = none :=
  ⟨(writeStopOutcome_some hs).1, (writeStopOutcome_some hs).2.1, rfl, writeStopOutcome_none rfl⟩

/-- Non-vacuity for `remind_at_most_once`, `reminderDecision_some`, and `reminderDecision_none`. -/
example :
    (.none : Reminders) = .none ∧
    ((.one : Reminders) = Reminders.none.give ∧ noFinishStep true .none = .remind) ∧
    (EndFacts.plain { own := true, noCall := true } = false ∨ noFinishStep true .one = .endRun) :=
  ⟨remind_at_most_once .none rfl,
   reminderDecision_some (rfl : reminderDecision true .none { own := true, noCall := true } = some .one),
   reminderDecision_none (rfl : reminderDecision true .one { own := true, noCall := true } = none)⟩

end LungSpec.Outcome
