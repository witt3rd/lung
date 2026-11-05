import Lean.Data.Json
import LungSpec.Stored
import LungSpec.Codec
/-! # The typed outcome: how a run ends (docs/decisions/0019-typed-outcomes.md)

Every run ends in **exactly one typed outcome**, a closed sum of four: `done`, `doneWithAssumptions`, `blocked (kind, reason)`, `needsClarification (question, default)`. The harness reads the outcome, never a
paragraph: a requester learns *done or not, and why* from the constructor and its closed `Kind`, not from words.

* **Closed** (`Tag.mem_all`, `Kind.mem_all`, `Kind.ofName_name`): four tags, ten blocked kinds, each with one name; a word that names none is refused, there is no default.
* **The model names what only the model can know** (`parse_byModel`): of the ten kinds the model may claim six (what a requester acts on differently); `badPath`, `budget`, `runFailed` and `noFinish` are the
  harness's own and `parse` never produces them from a model's arguments.
* **Nothing the parser trusts is free text** (`decodeRaw_tag`, `decodeRaw_kind`): the tag and the kind are read from the typed fields `outcome` and `kind` alone, and only by a table (`Tag.ofName`, `Kind.ofName`). The
  free-text fields (`reason`, `question`, `default`, each assumption, each quoted span) are bounded and shown to a reader; none of them decides a constructor, a kind, or what the machine does next.
* **Bounded and non-empty** (`parse_ok`, `decode_ok`): a model's text is clipped to `maxText`, its lists to `maxItems`; an outcome with no assumption, no reason, no question or no default is not an outcome
  (`doneWithAssumptions` with nothing assumed is `done`; `blocked` without a reason is a shrug; `needsClarification` without a default is a stall). The call refuses it (`valid` is `parse.isSome`) and the
  model tries again.
* **The journal reads it back** (`decodeRaw_toJson`, `decode_toJson`): the record a run ends with (`Entry.record "outcome"`, `finalize`) decodes to the outcome that was written.
* **The one end** (`finalize_once`): the record is written the first time a run ends and never again (the report is set once, `HostDrive.firstReport`).
* **Every end is an outcome** (`ofReport`, a total function; `ofReport_ok`): a reply that carries a valid `finish` call is that call's outcome (`ofReport_finish`); a failure is `blocked` with a kind
  (`ofFailure`: a spent budget is `budget`); a reply without a valid `finish` is `blocked` too: `budget` when it was the final call (**a cut-off is forced to end in one**, `ofReport_final`), `noFinish` otherwise,
  carrying the model's last words, clipped, as the reason.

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
  | budget | runFailed | noFinish
  deriving DecidableEq, Repr

def Kind.all : List Kind :=
  [.readOnlyPath, .protectedPath, .badPath, .redBase, .missingInput, .noAccess, .contradiction, .budget, .runFailed, .noFinish]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

def Kind.name : Kind → String
  | .readOnlyPath => "readOnlyPath" | .protectedPath => "protectedPath" | .badPath => "badPath" | .redBase => "redBase" | .missingInput => "missingInput"
  | .noAccess => "noAccess" | .contradiction => "contradiction" | .budget => "budget" | .runFailed => "runFailed" | .noFinish => "noFinish"

/-- The kind a word stands for; `none` for a word that names none (there is no default kind). -/
def Kind.ofName (n : String) : Option Kind := Kind.all.find? (·.name == n)

theorem Kind.ofName_name (k : Kind) : Kind.ofName k.name = some k := by cases k <;> decide

theorem Kind.name_ofName {n : String} {k : Kind} (h : Kind.ofName n = some k) : k.name = n := by
  have := List.find?_some h
  simpa using this

/-- The kinds a model may claim in its `finish`: what it can see and a requester can act on. The rest are the harness's (a path it refused, a spent allowance, a failed run, a run that did not finish). -/
def Kind.byModel : Kind → Bool
  | .readOnlyPath | .protectedPath | .redBase | .missingInput | .noAccess | .contradiction => true
  | .badPath | .budget | .runFailed | .noFinish => false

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

/-- The longest a free-text field is, in characters, and the most items a list holds. -/
def maxText : Nat := 600
def maxItems : Nat := 8

def textOk (s : String) : Bool := decide (s.length ≤ maxText)
def fullOk (s : String) : Bool := decide (0 < s.length ∧ s.length ≤ maxText)
def evOk (ev : List Evidence) : Bool := decide (ev.length ≤ maxItems) && ev.all fun e => fullOk e.call && textOk e.span

/-- **Well-formed**: bounded everywhere, and the text that must say something does (`done_with_assumptions` assumes something, `blocked` says why, `needs_clarification` asks and has a default). -/
def Outcome.ok : Outcome → Bool
  | .done ev => evOk ev
  | .doneWithAssumptions as ev => !as.isEmpty && decide (as.length ≤ maxItems) && as.all fullOk && evOk ev
  | .blocked _ r ev => fullOk r && evOk ev
  | .needsClarification q d ev => fullOk q && fullOk d && evOk ev

/-- Cut a text to `n` characters. -/
def clip (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

theorem clip_length (n : Nat) (s : String) : (clip n s).length ≤ n := by
  simp [clip, String.length_ofList]
  omega

theorem clip_of_length_le {n : Nat} {s : String} (h : s.length ≤ n) : clip n s = s := by
  simp only [clip]
  rw [List.take_of_length_le (by simpa [String.length] using h)]
  exact String.ofList_toList

def Evidence.clip (e : Evidence) : Evidence := ⟨Outcome.clip maxText e.call, Outcome.clip maxText e.span⟩

/-- A model's outcome cut to the bounds: every text to `maxText`, every list to `maxItems`. -/
def Outcome.clipped : Outcome → Outcome
  | .done ev => .done (ev.take maxItems |>.map Evidence.clip)
  | .doneWithAssumptions as ev => .doneWithAssumptions ((as.take maxItems).map (clip maxText)) (ev.take maxItems |>.map Evidence.clip)
  | .blocked k r ev => .blocked k (clip maxText r) (ev.take maxItems |>.map Evidence.clip)
  | .needsClarification q d ev => .needsClarification (clip maxText q) (clip maxText d) (ev.take maxItems |>.map Evidence.clip)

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

/-- **A model's `finish` arguments** as an outcome: the typed fields, clipped to the bounds, well-formed, and a kind only of the model's own. `none` refuses the call (a call whose arguments do not fit is answered as bad arguments). -/
def parse (j : Json) : Option Outcome :=
  ((decodeRaw j).map Outcome.clipped).filter fun o => o.ok && match o with | .blocked k _ _ => k.byModel | _ => true

/-! ## The report: how a run's end becomes its one outcome -/

/-- The words a failed run's reason has (its kind, as the machine names it). -/
def failureName : FailureKind → String
  | .contentPolicy => "contentPolicy" | .refusal => "refusal" | .auth => "auth" | .forbidden => "forbidden" | .overflow => "overflow" | .quota => "quota" | .config => "config"
  | .provider => "provider" | .doomLoop => "doomLoop" | .interrupted => "interrupted" | .budgetExhausted => "budgetExhausted" | .oversized => "oversized"
  | .notAccepting => "notAccepting" | .queueFull => "queueFull"

def failedReason (k : FailureKind) : String := "the run failed: " ++ failureName k

/-- A failure's kind of block: a spent budget is `budget`; a refused credential, permission or spend is `noAccess`; the rest is `runFailed`. -/
def ofFailure : FailureKind → Kind
  | .budgetExhausted => .budget
  | .auth | .forbidden | .quota => .noAccess
  | _ => .runFailed

/-- The name of the tool that ends a run. -/
def finishName : String := "finish"

/-- The outcome a reply's first `finish` call carries, if its arguments read. -/
def finishOf (text : String) : Option Outcome :=
  (Stored.decodeAssistant text).bind fun d => (d.2.toList.find? (·.name == finishName)).bind fun c => ((Json.parse c.args).toOption).bind parse

/-- What a run that ended without a valid `finish` says: the last words it had, clipped, after a fixed lead. -/
def lead (final : Bool) : String :=
  if final then "the allowance was used and the final call made no valid finish; its last words: " else "the run ended without calling finish; its last words: "

def lastWords (final : Bool) (text : String) : String := lead final ++ clip 400 text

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
  cases k <;> decide

theorem lead_len (b : Bool) : 0 < (lead b).length ∧ (lead b).length ≤ 100 := by cases b <;> decide

theorem lastWords_ok (final : Bool) (text : String) : fullOk (lastWords final text) = true := by
  have hc := clip_length 400 text
  have hl := lead_len final
  simp only [fullOk, lastWords, String.length_append, decide_eq_true_eq, maxText]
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

end LungSpec.Outcome
