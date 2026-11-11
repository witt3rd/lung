import LungSpec.PathGuard
import Lean.Data.Json
import LungSpec.Stored
import LungSpec.Codec
/-! # The typed outcome: how a run ends (docs/decisions/0020-typed-outcomes.md)

Every run ends in **exactly one typed outcome**, a closed sum of four: `done`, `doneWithAssumptions`, `blocked (kind, reason)`, `needsClarification (question, default)`. The harness reads the outcome, never a
paragraph: a requester learns *done or not, and why* from the constructor and its closed `Kind`, not from words.

* **Closed** (`Tag.mem_all`, `Kind.mem_all`, `Kind.ofName_name`): four tags, eleven blocked kinds, each with one name; a word that names none is refused, there is no default.
* **The model names what only the model can know** (`parse_byModel`): of the eleven kinds the model may claim six (what a requester acts on differently); `badPath`, `budget`, `runFailed`, `noFinish` and `providerStall` are the
  harness's own and `parse` never produces them from a model's arguments.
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
open Lean

namespace LungSpec.Outcome

/-! ## The alphabet -/

/-- The four ways a run ends. -/
inductive Tag where
  | done | doneWithAssumptions | blocked | needsClarification
  deriving DecidableEq, Repr

def Tag.all : List Tag := [.done, .doneWithAssumptions, .blocked, .needsClarification]

theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by cases t <;> simp [Tag.all]

def Tag.name : Tag → String
  | .done => "done" | .doneWithAssumptions => "done_with_assumptions" | .blocked => "blocked" | .needsClarification => "needs_clarification"

def Tag.ofName (n : String) : Option Tag := Tag.all.find? (·.name == n)

theorem Tag.ofName_name (t : Tag) : Tag.ofName t.name = some t := by cases t <;> decide

/-- Why a run could not be done, as something a requester acts on differently: re-route to a lane that may write there, hold until the base is green, resize or split, ask for access, fix the request. -/
inductive Kind where
  | readOnlyPath | protectedPath | badPath | redBase | missingInput | noAccess | contradiction
  | budget | runFailed | noFinish | providerStall
  deriving DecidableEq, Repr

def Kind.all : List Kind :=
  [.readOnlyPath, .protectedPath, .badPath, .redBase, .missingInput, .noAccess, .contradiction, .budget, .runFailed, .noFinish, .providerStall]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

def Kind.name : Kind → String
  | .readOnlyPath => "readOnlyPath" | .protectedPath => "protectedPath" | .badPath => "badPath" | .redBase => "redBase" | .missingInput => "missingInput"
  | .noAccess => "noAccess" | .contradiction => "contradiction" | .budget => "budget" | .runFailed => "runFailed" | .noFinish => "noFinish" | .providerStall => "providerStall"

/-- The kind a word stands for; `none` for a word that names none (there is no default kind). -/
def Kind.ofName (n : String) : Option Kind := Kind.all.find? (·.name == n)

theorem Kind.ofName_name (k : Kind) : Kind.ofName k.name = some k := by cases k <;> decide

theorem Kind.name_ofName {n : String} {k : Kind} (h : Kind.ofName n = some k) : k.name = n := by
  have := List.find?_some h
  simpa using this

/-- The kinds a model may claim in its `finish`: what it can see and a requester can act on. The rest are the harness's (a path it refused, a spent allowance, a failed run, a run that did not finish). -/
def Kind.byModel : Kind → Bool
  | .readOnlyPath | .protectedPath | .redBase | .missingInput | .noAccess | .contradiction => true
  | .badPath | .budget | .runFailed | .noFinish | .providerStall => false

/-! ## The outcome -/

/-- A cited tool result: the provider's id of the call, and a quoted span of its result (`""`: the whole result). -/
structure Evidence where
  call : String
  span : String
  deriving DecidableEq, Repr

inductive Outcome where
  | done (evidence : List Evidence)
  | doneWithAssumptions (assumptions : List String) (evidence : List Evidence)
  | blocked (kind : Kind) (reason : String) (evidence : List Evidence)
  | needsClarification (question default : String) (evidence : List Evidence)
  deriving DecidableEq, Repr

def Outcome.tag : Outcome → Tag
  | .done _ => .done | .doneWithAssumptions _ _ => .doneWithAssumptions | .blocked _ _ _ => .blocked | .needsClarification _ _ _ => .needsClarification

/-- The call ids an outcome cites. -/
def Outcome.evidence : Outcome → List Evidence
  | .done ev | .doneWithAssumptions _ ev | .blocked _ _ ev | .needsClarification _ _ ev => ev

def fullOk (s : String) : Bool := decide (0 < s.length)
def evOk (ev : List Evidence) : Bool := ev.all fun e => fullOk e.call

/-- **Well-formed**: the text that must say something does (`done_with_assumptions` assumes something, `blocked` says why, `needs_clarification` asks and has a default). Nothing is bounded above. -/
def Outcome.ok : Outcome → Bool
  | .done ev => evOk ev
  | .doneWithAssumptions as ev => !as.isEmpty && as.all fullOk && evOk ev
  | .blocked _ r ev => fullOk r && evOk ev
  | .needsClarification q d ev => fullOk q && fullOk d && evOk ev

/-! ## The words on the wire: the `finish` call's arguments, and the journal's record

One shape for both: `{"outcome": tag, "assumptions": [..], "kind": .., "reason": .., "question": .., "default": .., "evidence": [{"call": .., "span": ..}]}`, the fields each tag reads. -/

def Evidence.toJson (e : Evidence) : Json := Json.mkObj [("call", e.call), ("span", e.span)]

def evJson (ev : List Evidence) : Json := Json.arr (ev.map Evidence.toJson).toArray

def Outcome.fields : Outcome → List (String × Json)
  | .done ev => [("outcome", "done"), ("evidence", evJson ev)]
  | .doneWithAssumptions as ev => [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (as.map Json.str).toArray), ("evidence", evJson ev)]
  | .blocked k r ev => [("outcome", "blocked"), ("kind", k.name), ("reason", r), ("evidence", evJson ev)]
  | .needsClarification q d ev => [("outcome", "needs_clarification"), ("question", q), ("default", d), ("evidence", evJson ev)]

def Outcome.toJson (o : Outcome) : Json := Json.mkObj o.fields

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

theorem evJson_get (ev : List Evidence) : (evJson ev).getArr? = .ok (ev.map Evidence.toJson).toArray := rfl

theorem Evidence.ofJson_toJson (e : Evidence) : Evidence.ofJson e.toJson = some e := by
  have h0 : (Evidence.toJson e).getObjVal? "call" = .ok (Json.str e.call) := Records.mkObj_get _ ["call", "span"] rfl (by decide) (by simp)
  have h1 : (Evidence.toJson e).getObjVal? "span" = .ok (Json.str e.span) := Records.mkObj_get _ ["call", "span"] rfl (by decide) (by simp)
  simp [Evidence.ofJson, getS, h0, h1, Json.getStr?, Except.toOption, pure, Except.pure]

theorem evidence_roundtrip (ev : List Evidence) : (ev.map Evidence.toJson).mapM Evidence.ofJson = some ev := by
  induction ev with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.mapM_cons, Evidence.ofJson_toJson, ih]; rfl

def Outcome.keys : Outcome → List String
  | .done _ => ["outcome", "evidence"]
  | .doneWithAssumptions _ _ => ["outcome", "assumptions", "evidence"]
  | .blocked _ _ _ => ["outcome", "kind", "reason", "evidence"]
  | .needsClarification _ _ _ => ["outcome", "question", "default", "evidence"]

theorem Outcome.keys_nodup (o : Outcome) : o.keys.Nodup := by cases o <;> simp [Outcome.keys]

theorem toJson_get (o : Outcome) {k : String} {v : Json} (hm : (k, v) ∈ o.fields) : o.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get o.fields o.keys (by cases o <;> rfl) o.keys_nodup hm

theorem evidenceOf_of {j : Json} {ev : List Evidence} (h : j.getObjVal? "evidence" = .ok (evJson ev)) : evidenceOf j = some ev := by
  simp only [evidenceOf, h, evJson]
  have hg : (Json.arr (ev.map Evidence.toJson).toArray).getArr? = .ok (ev.map Evidence.toJson).toArray := rfl
  rw [hg]
  simp only [Except.toOption]
  exact evidence_roundtrip ev

theorem evidenceOf_toJson (o : Outcome) : evidenceOf o.toJson = some o.evidence :=
  evidenceOf_of (toJson_get o (by cases o <;> simp [Outcome.fields, Outcome.evidence]))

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
  | failure k => simp [ofReport, Outcome.ok, failedReason_ok, evOk]
  | ref h n =>
    simp only [ofReport]
    cases hf : finishOf (store.getD h "") with
    | some o => exact finishOf_ok hf
    | none => simp [Outcome.ok, lastWords_ok, evOk]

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
    simp only [Outcome.ok, fullOk, evOk, Bool.and_eq_true, decide_eq_true_eq, List.all_nil, and_true]
    exact hl

theorem writeStopOutcome_none {ro : List String} {work : String} {error : Option String} {outs : List String}
    (h : Feasibility.writeBlock ro work error outs = []) : writeStopOutcome ro work error outs = none := by
  simp [writeStopOutcome, h]

/-- **The contract is on** when the environment asks for it (`LUNG_OUTCOMES=1`) and the process is a solo coder (a crew or validator; the chief and steward end in their own reports): then the profile has a
finish tool and the final call keeps its tools. Off by default. -/
def enabled (var : Option String) (solo : Bool) : Bool := var == some "1" && solo

theorem enabled_off (solo : Bool) : enabled none solo = false := rfl

theorem enabled_iff (var : Option String) (solo : Bool) : enabled var solo = true ↔ var = some "1" ∧ solo = true := by
  simp [enabled]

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

end LungSpec.Outcome
