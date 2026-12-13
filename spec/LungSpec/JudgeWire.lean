
import LungSpec.Judge
import LungSpec.Permille
import LeanJson.Compat
/-! # JudgeWire: the WIRE CONTRACT of the Judge port (decision 0026)

Decision 0026 is *the model judges, the code decides*: a Judge is a decision model asked one typed question, its answer
is typed data in permille naturals, and a truth table in `spec/` turns that answer into the decision. `LungSpec.Judge`
holds the table's types (`Thresholds`, `Judgment`, `tri`, `decide1`/`decide2`) and `LungSpec.Permille` holds the
**number rule** (a JSON number read as the nearest permille, ties up, `none` for anything that is not a probability).
This module is the contract between them and the real endpoint, and it restates neither.

The wire (measured 2026-11-08, `POST https://openrouter.ai/api/alpha/decisions`, model `typesafe/jev-1.14`): a
`Request` is a `model`, a **state** (a free-form JSON object) and named typed **questions**; a reply carries one
answer per asked question under the same name. A `noul` question is yes/no and its answer is **the probability that
the answer is yes**; a `choice` question offers named options and its answer names one of them plus a probability per
option; a `score` question is a position on an ordered scale and its answer carries a probability per label. There is
**no prose and no explanation** in an answer, and all questions of a request are answered independently.

* **Permille, never floats.** Every probability this module stores is a permille `Nat` (0 to 1000, `Judge.lean`'s
  convention), read by `Permille.permilleOf`. A number that rule rejects is a `DecodeError`, **never clamped**
  (`(b)`).
* **Fail closed.** `judgmentOf` answers `.answer p` for a decoded `noul` and `.failed` for everything else — a decode
  error, an absent name, an answer of another type (`(d)`). A failed call is an ERROR and never an answer (0026).
* **Exact names.** A reply is read only when its answer names are EXACTLY the asked names, compared as **sets** (the
  toolchain's objects are sorted maps, so their order is not the asker's order) and answered in the **request's** order
  (`(c)`).

**What this module's theorems say, and what they rule out.** (a) `Request.toJson_carries_question` with
`Question.toJson_type`/`_instructions`/`_criteria`: every question of a distinct-named request goes out under its name
with its own type, wording and criteria. (b) `decode_rejects_noul_probability` and
`decode_rejects_choice_probability`, on the number rule `readProbabilities_none` / `decodeNoul_probability` /
`decodeChoice_probability`: a probability number `Permille.permilleOf` refuses fails the decode, so nothing is ever
clamped into a probability. (c) `decode_ok_names` and `decode_names_mismatch`: a reply is read only when its names are
exactly the asked ones (as sets, in any order — `decode_order_insensitive` is one example) and is handed back in the
request's order. (d) `judgmentOf_error`, `judgmentOf_absent`, `judgmentOf_choice`, `judgmentOf_score`,
`judgmentOf_answer_iff`, `judgmentOf_ne_failed`, `judge_failed_of_error`, `judge_failed_of_not_noul`: `failed` for
every decode error, every absent name and every wrong-typed answer, `answer p` for a decoded `noul` and for nothing
else. (e) `live`, `live_judge`, `live_names`: the captured response of 2026-11-08 decodes to its three answers, by
`rfl` on a hand-built `Json` value. Also: `decodeScore_count` (a score with the wrong set of probabilities is
`count`, never repaired), `decode_notObject`, and `decode_noul_ends` (0, 1 and 0.96 print as 0, 1000 and 960
permille). Every theorem with a hypothesis has a named `…_witness` beside it in the witness section.

What is **not** proved: that the endpoint answers at all, that its probabilities are calibrated, and that a host
serves this codec over `substrate/http.c` (the provider's contract, `docs/trust-boundary.md`); that a JSON object
holding one key twice cannot be built (`Json` objects are the toolchain's sorted maps, which hold each key once).
Pure: no I/O, no heuristic, no float, no numeric limit. The
question wording lives in `LungSpec.Questions` (`RouteQuestions.lean` is merged into it by a later change). -/

namespace LungSpec
namespace JudgeWire
open LeanJson.Compat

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

private theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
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


/-! ## The typed question -/

/-- One question of a request. A `noul` is yes/no and asks the probability of yes, with a criterion for `true` and one
for `false`; a `choice` offers an ordered list of (key, criterion) options; a `score` is an ordered list of labels.
Each carries the `instructions` the model reads. The order of a `choice`'s options and of a `score`'s labels is the
order their probabilities are read in, and it is never permuted. -/
inductive Question where
  /-- Yes/no: `ifTrue` is the criterion for yes, `ifFalse` the criterion for no. -/
  | noul (instructions : String) (ifTrue ifFalse : String)
  /-- One option out of several: an ordered list of (key, criterion). -/
  | choice (instructions : String) (options : List (String × String))
  /-- A position on an ordered scale: the labels, first to last. -/
  | score (instructions : String) (labels : List String)
  deriving Repr, DecidableEq

namespace Question

/-- The question's wording, as the model reads it. -/
def instructions : Question → String
  | .noul i _ _ => i
  | .choice i _ => i
  | .score i _ => i

/-- The question's wire type: exactly the `type` a reply to it must carry. -/
def typeName : Question → String
  | .noul _ _ _ => "noul"
  | .choice _ _ => "choice"
  | .score _ _ => "score"

/-- The `criteria` of a question: the two criteria of a `noul` under `true` and `false`, an object of (key,
criterion) for a `choice`, and the array of labels for a `score`. -/
def criteria : Question → Json
  | .noul _ t f => Json.mkObj [("true", .str t), ("false", .str f)]
  | .choice _ os => Json.mkObj (os.map fun o => (o.1, Json.str o.2))
  | .score _ ls => Json.arr ((ls.map Json.str).toArray)

/-- **A question on the wire**: an object built from exactly the three members `type`, `instructions` and
`criteria` (`toJson_type`, `toJson_instructions` and `toJson_criteria` read each of them back). -/
def toJson (q : Question) : Json :=
  Json.mkObj [("type", .str q.typeName), ("instructions", .str q.instructions), ("criteria", q.criteria)]

/-- **(a)** A question's wire object carries its **type** under `type`. -/
theorem toJson_type (q : Question) : q.toJson.getObjVal? "type" = .ok (.str q.typeName) :=
  mkObj_get _ ["type", "instructions", "criteria"] rfl (by decide) (by simp)

/-- **(a)** A question's wire object carries its **wording** under `instructions`. -/
theorem toJson_instructions (q : Question) : q.toJson.getObjVal? "instructions" = .ok (.str q.instructions) :=
  mkObj_get _ ["type", "instructions", "criteria"] rfl (by decide) (by simp)

/-- A question's wire object carries its criteria under `criteria`. -/
theorem toJson_criteria (q : Question) : q.toJson.getObjVal? "criteria" = .ok q.criteria :=
  mkObj_get _ ["type", "instructions", "criteria"] rfl (by decide) (by simp)

end Question

/-! ## The request -/

/-- **One request to the decision model**: the `model`, a `state` (any JSON object: the data the questions are asked
about) and the named `questions`, in the order they are asked. -/
structure Request where
  /-- The model name on the wire, e.g. `typesafe/jev-1.14`. -/
  model : String
  /-- The free-form JSON object the questions are asked about. -/
  state : Json
  /-- The named questions, in the order they are asked and answered. -/
  questions : List (String × Question)

namespace Request

/-- The asked names, in the order asked: the contract `(c)` compares a reply's names to this list as a set, and
answers in this order. -/
def names (r : Request) : List String := r.questions.map Prod.fst

/-- The questions as JSON members: each under its name, its own wire object as the value. -/
def questionsOf (r : Request) : List (String × Json) := r.questions.map fun p => (p.1, p.2.toJson)

/-- The `questions` object of a request. -/
def questionsJson (r : Request) : Json := Json.mkObj (questionsOf r)

/-- **A request on the wire**: an object built from the three members the endpoint takes — `model`, `state` and
`questions` (`toJson_model`, `toJson_state` and `toJson_questions` read them back). -/
def toJson (r : Request) : Json :=
  Json.mkObj [("model", .str r.model), ("state", r.state), ("questions", questionsJson r)]

/-- The request's wire object carries its questions under `questions`. -/
theorem toJson_questions (r : Request) : r.toJson.getObjVal? "questions" = .ok (questionsJson r) :=
  mkObj_get _ ["model", "state", "questions"] rfl (by decide) (by simp)

/-- The request's wire object carries the model's name under `model`. -/
theorem toJson_model (r : Request) : r.toJson.getObjVal? "model" = .ok (.str r.model) :=
  mkObj_get _ ["model", "state", "questions"] rfl (by decide) (by simp)

/-- The request's wire object carries the state under `state`. -/
theorem toJson_state (r : Request) : r.toJson.getObjVal? "state" = .ok r.state :=
  mkObj_get _ ["model", "state", "questions"] rfl (by decide) (by simp)

/-- The names `questionsOf` writes are the request's asked names, in its order. -/
theorem map_fst_questionsOf (r : Request) : (questionsOf r).map Prod.fst = names r := by
  simp [questionsOf, names, List.map_map, Function.comp_def]

/-- Every question of a request whose names are **distinct** is found in the `questions` object under its own name,
holding its own wire object (the object maps each key once, so one question per name). -/
theorem questions_get {r : Request} (hnd : (names r).Nodup) {name : String} {q : Question}
    (h : (name, q) ∈ r.questions) : (questionsJson r).getObjVal? name = .ok q.toJson :=
  mkObj_get (questionsOf r) (names r) (map_fst_questionsOf r) hnd
    (List.mem_map.mpr ⟨(name, q), h, rfl⟩)

/-- **(a)** **The request carries every question under its name, with its type**: when the request's names are
distinct, a question in the request is found in the `questions` object under its name, and what is there names the
question's own wire type. -/
theorem toJson_carries_question {r : Request} (hnd : (names r).Nodup) {name : String} {q : Question}
    (h : (name, q) ∈ r.questions) :
    (questionsJson r).getObjVal? name = .ok q.toJson ∧
      q.toJson.getObjVal? "type" = .ok (.str q.typeName) :=
  ⟨questions_get hnd h, Question.toJson_type q⟩

end Request

/-! ## The answers -/

/-- **One answer, decoded**: `noul p` is a yes-probability `p`; `choice k ps` is the option `k` and a probability per
offered key, in the question's order, as `decodeChoice` builds it; `score ps` is one probability per label of the
scale, in its order, as `decodeScore` builds it. Every probability is a permille `Nat` (0 to 1000): `Judge.lean`'s
convention, never a float. -/
inductive Answer where
  /-- A `noul` answer: the probability that the answer is yes. -/
  | noul (p : Nat)
  /-- A `choice` answer: the chosen key and a probability per offered key, in the question's order (as `decodeChoice`
  builds it). -/
  | choice (key : String) (probabilities : List (String × Nat))
  /-- A `score` answer: a probability per label, in the question's order (as `decodeScore` builds it). -/
  | score (probabilities : List Nat)
  deriving Repr, DecidableEq

/-- Why a reply is not a set of answers. `detail` is the whole text; **nothing is ever repaired, clamped or
defaulted** (0026: a failed call is an error and never an answer). -/
structure DecodeError where
  /-- What is wrong with the reply. -/
  detail : String
  deriving Repr, DecidableEq

namespace DecodeError

/-- The reply has no `answers` object. -/
def notObject : DecodeError := ⟨"the reply's answers must be a JSON object"⟩

/-- The answer names are not exactly the asked names. -/
def names : DecodeError := ⟨"the answer names must be exactly the asked names"⟩

/-- An asked question has no answer under its name. -/
def absent : DecodeError := ⟨"an asked question has no answer"⟩

/-- The answer's `type` is not the asked question's type. -/
def wrongType : DecodeError := ⟨"the answer's type is not the asked question's type"⟩

/-- A field is missing, or is not the kind of JSON the wire names. -/
def shape : DecodeError := ⟨"a field is missing or is not the JSON the wire names"⟩

/-- A probability is not a probability: `Permille.permilleOf` refused it. -/
def probability : DecodeError := ⟨"a probability is not a number between 0 and 1"⟩

/-- A `choice` answer names a key that was not offered. -/
def key : DecodeError := ⟨"a choice names a key that was not offered"⟩

/-- The probabilities do not name exactly the offered keys or labels, once each. -/
def count : DecodeError := ⟨"the probabilities must name exactly the offered keys or labels, once each"⟩

end DecodeError

/-! ## Concrete reply values, built by name (used by the theorems and their witnesses) -/

/-- A `noul` answer on the wire. -/
def noulJson (n : JsonNumber) : Json := Json.mkObj [("type", .str "noul"), ("noul", .num n)]

/-- A `choice` answer on the wire. -/
def choiceJson (key : String) (ps : List (String × Json)) : Json :=
  Json.mkObj [("type", .str "choice"), ("choice", .str key), ("probabilities", Json.mkObj ps)]

/-- A `score` answer on the wire: its probabilities keyed by label position. -/
def scoreJson (ps : List (String × Json)) : Json :=
  Json.mkObj [("type", .str "score"), ("probabilities", Json.mkObj ps)]

/-- A reply carrying the answers under `answers`. -/
def replyWith (ps : List (String × Json)) : Json := Json.mkObj [("answers", Json.mkObj ps)]

/-- A one-question request. -/
def oneRequest (name : String) (q : Question) : Request := ⟨"m", Json.mkObj [], [(name, q)]⟩

/-! ## Reading a reply -/

/-- The `answers` object of a reply, or `none` when the reply has none. -/
def answersOf (reply : Json) : Option (SMap Json) :=
  match reply.getObjVal? "answers" with
  | .ok (.obj t) => some t
  | _ => none

/-- The names of an object's members. The object is a **sorted** map, so this is its order, never the asker's: `(c)`
compares names as a set and answers in the request's order. -/
def objectNames (t : SMap Json) : List String := t.toList.map Prod.fst

/-- **Are the names exactly the asked ones, as SETS?** Every name of one list is in the other and back; the result
says nothing about either list's order, which is the point. -/
def namesMatch (ks asked : List String) : Bool :=
  ks.all (fun k => asked.contains k) && asked.all (fun k => ks.contains k)

/-- **A list matches itself**: the name test accepts the asked names as they stand (order included). That the test
ignores order is `namesMatch_comm`; that a decoded reply answers exactly the asked names is `(c)`. -/
theorem namesMatch_self (ks : List String) : namesMatch ks ks = true := by
  have h1 : ks.all (fun k => ks.contains k) = true := by
    rw [List.all_eq_true]
    intro k hk
    exact List.contains_iff_mem.mpr hk
  unfold namesMatch
  rw [h1]
  rfl

/-- A matched pair of name lists is a pair of the same **set**, in whatever order. -/
theorem namesMatch_true {ks asked : List String} (h : namesMatch ks asked = true) :
    (∀ k ∈ ks, k ∈ asked) ∧ (∀ k ∈ asked, k ∈ ks) := by
  have h1 : ks.all (fun k => asked.contains k) = true := by
    unfold namesMatch at h
    rw [Bool.and_eq_true] at h
    exact h.1
  have h2 : asked.all (fun k => ks.contains k) = true := by
    unfold namesMatch at h
    rw [Bool.and_eq_true] at h
    exact h.2
  constructor
  · rw [List.all_eq_true] at h1
    intro k hk
    exact List.contains_iff_mem.mp (h1 k hk)
  · rw [List.all_eq_true] at h2
    intro k hk
    exact List.contains_iff_mem.mp (h2 k hk)

/-- **The name test is symmetric** (`(c)` compares sets, so order never decides whether a reply is read). -/
theorem namesMatch_comm {ks asked : List String} : namesMatch ks asked = namesMatch asked ks := by
  unfold namesMatch
  rw [Bool.and_comm]

/-- The `type` of an answer is the asked question's: the wire type read off the answer, `false` when it has none. -/
def hasType (j : Json) (s : String) : Bool :=
  match j.getObjVal? "type" with
  | .ok (.str t) => t == s
  | _ => false

/-- A JSON number field: `none` when it is absent or is no number. -/
def numberField? (j : Json) (k : String) : Option JsonNumber :=
  match j.getObjVal? k with
  | .ok (.num n) => some n
  | _ => none

/-- A JSON string field: `none` when it is absent or is no string. -/
def stringField? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- The `probabilities` object of an answer: a probability per offered key or label. -/
def probabilitiesOf (j : Json) : Option (SMap Json) :=
  match j.getObjVal? "probabilities" with
  | .ok (.obj t) => some t
  | _ => none

/-- The names a `score`'s probabilities are under: the label positions, `"0"`, `"1"`, ... in order. The endpoint's
`score` probabilities are keyed by index, so this is the set a well-formed score answer names. -/
def indexNames (n : Nat) : List String := (List.range n).map toString

/-- **A one-member object reads its member by name**: the member `(k, v)` of a map built from one pair is found under
`k`. (No parser takes part: the map is built by name.) -/
theorem get_ofList_single (k : String) (v : Json) :
    (SMap.ofList [(k, v)]).get? k = some v :=
  SMap.get?_insert SMap.empty k v

/-- **One probability per name, read by the number rule**: for each name in order, its number read as a permille by
`Permille.permilleOf`. A name that is absent or no number is `DecodeError.shape`; a number the rule rejects is
`DecodeError.probability`, **never a clamp**. -/
def readProbabilities :
    List String → SMap Json → Except DecodeError (List (String × Nat))
  | [], _ => .ok []
  | k :: ks, t =>
      match t.get? k with
      | some (.num n) =>
          match Permille.permilleOf n with
          | some p =>
              match readProbabilities ks t with
              | .ok ps => .ok ((k, p) :: ps)
              | .error e => .error e
          | none => .error DecodeError.probability
      | _ => .error DecodeError.shape

/-- A rejected number at the head of a probability list makes the reading fail: `DecodeError.probability`, never a
clamped or defaulted one. (`(b)`'s two statements about the whole decode are `decode_rejects_noul_probability` and
`decode_rejects_choice_probability`.) -/
theorem readProbabilities_none {ks : List String} {t : SMap Json} {k : String}
    {n : JsonNumber} (hget : t.get? k = some (.num n)) (h : Permille.permilleOf n = none) :
    readProbabilities (k :: ks) t = .error DecodeError.probability := by
  simp only [readProbabilities, hget, h]

/-- A missing probability is `DecodeError.shape`, not a zero. -/
theorem readProbabilities_absent {ks : List String} {t : SMap Json} {k : String}
    (hget : t.get? k = none) : readProbabilities (k :: ks) t = .error DecodeError.shape := by
  simp only [readProbabilities, hget]


/-! ## The answer decoders: one per question type -/

/-- A `noul` answer: its `type` must be `noul`, its `noul` field a number, and that number read by the number rule.
Anything else is a `DecodeError`: a type that is not the question's is `wrongType`, a missing or non-numeric field is
`shape`, and a number the rule rejects is `probability` (`(b)`). -/
def decodeNoul (j : Json) : Except DecodeError Answer :=
  if hasType j "noul" then
    match numberField? j "noul" with
    | some n =>
        match Permille.permilleOf n with
        | some p => .ok (.noul p)
        | none => .error DecodeError.probability
    | none => .error DecodeError.shape
  else .error DecodeError.wrongType

/-- A rejected number in a `noul` answer makes that answer's decoding fail, with `DecodeError.probability`. -/
theorem decodeNoul_probability {j : Json} {n : JsonNumber}
    (ht : hasType j "noul" = true) (hn : numberField? j "noul" = some n)
    (h : Permille.permilleOf n = none) : decodeNoul j = .error DecodeError.probability := by
  unfold decodeNoul
  rw [ite_eq_left ht, hn]
  simp only
  rw [h]

/-- A `choice` answer: its `type` must be `choice`, its `choice` field a key that was **offered** (a key that was not
is `DecodeError.key`, never a guess), and its `probabilities` one number per offered key, in the question's order. A
number the rule rejects is `probability` (`(b)`), never a clamp. -/
def decodeChoice (options : List (String × String)) (j : Json) : Except DecodeError Answer :=
  if hasType j "choice" then
    match stringField? j "choice", probabilitiesOf j with
    | some k, some t =>
        if (options.map Prod.fst).contains k then
          if namesMatch (objectNames t) (options.map Prod.fst) then
            match readProbabilities (options.map Prod.fst) t with
            | .ok ps => .ok (.choice k ps)
            | .error e => .error e
          else .error DecodeError.count
        else .error DecodeError.key
    | _, _ => .error DecodeError.shape
  else .error DecodeError.wrongType

/-- A `choice` answer whose key is not one of the offered keys is `DecodeError.key`, whatever its probabilities:
the decoder never accepts an option the question did not put to the model. -/
theorem decodeChoice_key {options : List (String × String)} {j : Json} {k : String} {t : SMap Json}
    (ht : hasType j "choice" = true) (hk : stringField? j "choice" = some k)
    (hp : probabilitiesOf j = some t) (hno : (options.map Prod.fst).contains k = false) :
    decodeChoice options j = .error DecodeError.key := by
  unfold decodeChoice
  rw [ite_eq_left ht, hk, hp]
  simp only
  rw [ite_eq_right (by rw [hno]; exact Bool.false_ne_true)]

/-- A `choice` answer offering the two keys `a` and `b`, whose `a` probability the number rule refuses, does not
decode: `DecodeError.probability`, never a clamped entry. -/
theorem decodeChoice_probability {v : JsonNumber} (h : Permille.permilleOf v = none) :
    decodeChoice [("a", "A"), ("b", "B")] (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)])
      = .error DecodeError.probability := by
  have htype_get : (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]).getObjVal? "type" = .ok (.str "choice") :=
    mkObj_get _ ["type", "choice", "probabilities"] rfl (by decide) (by simp)
  have hch_get : (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]).getObjVal? "choice" = .ok (.str "a") :=
    mkObj_get _ ["type", "choice", "probabilities"] rfl (by decide) (by simp)
  have hprob_get : (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]).getObjVal? "probabilities" =
      .ok (Json.mkObj [("a", Json.num v), ("b", Json.num ⟨1, 0⟩)]) :=
    mkObj_get _ ["type", "choice", "probabilities"] rfl (by decide) (by simp)
  have ht : hasType (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]) "choice" = true := by
    simp [hasType, htype_get]
  have hk : stringField? (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]) "choice" = some "a" := by
    simp [stringField?, hch_get]
  have hp : probabilitiesOf (choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)]) =
      some (SMap.ofList [("a", Json.num v), ("b", Json.num ⟨1, 0⟩)]) := by
    simp [probabilitiesOf, hprob_get, Json.mkObj]
  have hc : (["a", "b"] : List String).contains "a" = true := rfl
  have hnm : namesMatch (objectNames (SMap.ofList [("a", Json.num v), ("b", Json.num ⟨1, 0⟩)]))
      ["a", "b"] = true := by
    simp +decide [namesMatch, objectNames, SMap.toList, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry]
  have hget : (SMap.ofList [("a", Json.num v), ("b", Json.num ⟨1, 0⟩)]).get? "a"
      = some (.num v) := by
    simp +decide [SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup]
  unfold decodeChoice
  simp only [List.map]
  rw [ite_eq_left ht]
  simp only [hk, hp]
  rw [ite_eq_left hc, ite_eq_left hnm]
  rw [readProbabilities_none (ks := ["b"]) hget h]

/-- A `score` answer: its `type` must be `score`, and its `probabilities` one number per label of the scale, keyed by
label position in order. A number the rule rejects is `probability` (`(b)`); a wrong set of labels is `count`, never
a reindexing. -/
def decodeScore (labels : List String) (j : Json) : Except DecodeError Answer :=
  if hasType j "score" then
    match probabilitiesOf j with
    | some t =>
        if namesMatch (objectNames t) (indexNames labels.length) then
          match readProbabilities (indexNames labels.length) t with
          | .ok ps => .ok (.score (ps.map Prod.snd))
          | .error e => .error e
        else .error DecodeError.count
    | none => .error DecodeError.shape
  else .error DecodeError.wrongType

/-- A `score` answer whose `probabilities` do not name one entry per label — here three labels asked, keys `0` and `1`
given — is `DecodeError.count`: the count is never repaired by inventing a label or dropping one. -/
theorem decodeScore_count :
    decodeScore ["low", "middle", "high"]
        (scoreJson [("0", .num ⟨0, 0⟩), ("1", .num ⟨1, 0⟩)]) = .error DecodeError.count := by
  have ht : hasType (scoreJson [("0", .num ⟨0, 0⟩), ("1", .num ⟨1, 0⟩)]) "score" = true := rfl
  have hp : probabilitiesOf (scoreJson [("0", .num ⟨0, 0⟩), ("1", .num ⟨1, 0⟩)])
      = some (SMap.ofList [("0", Json.num ⟨0, 0⟩), ("1", Json.num ⟨1, 0⟩)]) := rfl
  have hnm : namesMatch (objectNames (SMap.ofList [("0", Json.num ⟨0, 0⟩),
      ("1", Json.num ⟨1, 0⟩)])) (indexNames ["low", "middle", "high"].length) = false := rfl
  unfold decodeScore
  rw [ite_eq_left ht, hp]
  simp only
  rw [ite_eq_right (by rw [hnm]; exact Bool.false_ne_true)]

/-- **The answer to one question**, decoded by the question's own type: a `choice` is read against the keys it
offered and a `score` against the labels it names, so an answer to another type is `DecodeError.wrongType` (`(d)`). -/
def decodeAnswer (q : Question) (j : Json) : Except DecodeError Answer :=
  match q with
  | .noul _ _ _ => decodeNoul j
  | .choice _ os => decodeChoice os j
  | .score _ ls => decodeScore ls j

/-- An answer of **another type** does not decode: a `choice` answer put to a `noul` question is
`DecodeError.wrongType`, never a probability. (`(d)`'s `judgmentOf` turns that error into `.failed`.) -/
theorem decodeAnswer_noul_wrongType {i t f : String} {j : Json} (h : hasType j "noul" = false) :
    decodeAnswer (.noul i t f) j = .error DecodeError.wrongType := by
  unfold decodeAnswer decodeNoul
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- An answer of another type to a `choice` question is likewise `wrongType`. -/
theorem decodeAnswer_choice_wrongType {i : String} {os : List (String × String)} {j : Json}
    (h : hasType j "choice" = false) : decodeAnswer (.choice i os) j = .error DecodeError.wrongType := by
  simp only [decodeAnswer, decodeChoice]
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-! ## The reply -/

/-- One named question's answer from the reply's `answers` object: an absent name is `DecodeError.absent`, never a
default and never another question's answer. -/
def answerFor (t : SMap Json) (name : String) (q : Question) :
    Except DecodeError Answer :=
  match t.get? name with
  | none => .error DecodeError.absent
  | some a => decodeAnswer q a

/-- **An answer read from a one-member reply's object**: a map built from one pair answers its own name. -/
theorem answerFor_ofList_single (name : String) (a : Json) (q : Question) :
    answerFor (SMap.ofList [(name, a)]) name q = decodeAnswer q a := by
  unfold answerFor
  rw [get_ofList_single]

/-- Every asked question's answer, in the **request's order** (the reply's own order is its map's and is never read as
the answer order): the first failure stops the decoding and is returned. -/
def decodeAnswers (t : SMap Json) :
    List (String × Question) → Except DecodeError (List (String × Answer))
  | [] => .ok []
  | p :: ps =>
      match answerFor t p.1 p.2 with
      | .error e => .error e
      | .ok a =>
          match decodeAnswers t ps with
          | .error e => .error e
          | .ok rest => .ok ((p.1, a) :: rest)

/-- **A failing answer fails the whole decoding**: the first question whose answer does not read stops `decodeAnswers`
with that error, whatever the questions after it. -/
theorem decodeAnswers_head {t : SMap Json} {name : String} {q : Question}
    {rest : List (String × Question)} {e : DecodeError} (h : answerFor t name q = .error e) :
    decodeAnswers t ((name, q) :: rest) = .error e := by
  rw [decodeAnswers]
  rw [h]

/-- **`decode` — the reply read as answers.** The reply's `answers` object must name **exactly** the asked names, as
sets (`namesMatch`: the toolchain's maps are sorted, so name ORDER is not the asker's and is never trusted), and every
answer must decode as the question it answers; then the answers come back **in the request's order**. A reply with no
`answers` object is `notObject`, a wrong set of names is `names`, and any other fault is that answer's `DecodeError`.
Never a repair, never a default. -/
def decode (r : Request) (reply : Json) : Except DecodeError (List (String × Answer)) :=
  match answersOf reply with
  | none => .error DecodeError.notObject
  | some t =>
      if namesMatch (objectNames t) (Request.names r) then decodeAnswers t r.questions
      else .error DecodeError.names

/-- **A failing answer makes `decode` fail**: on a reply whose names are exactly the asked names, the **first** asked
question's answer not reading is the decoding's error — never a hole filled with a default. -/
theorem decode_answer_fails {r : Request} {reply : Json} {t : SMap Json}
    {name : String} {q : Question} {rest : List (String × Question)} {e : DecodeError}
    (ha : answersOf reply = some t) (hm : namesMatch (objectNames t) (Request.names r) = true)
    (hqs : r.questions = (name, q) :: rest) (h : answerFor t name q = .error e) :
    decode r reply = .error e := by
  rw [decode, ha]
  dsimp only
  rw [ite_eq_left hm, hqs, decodeAnswers_head h]

/-- A successful `decodeAnswers` answers exactly the asked names, in the asked order: the reply's order is never the
answers' order. -/
theorem decodeAnswers_names {t : SMap Json} :
    ∀ {qs : List (String × Question)} {as : List (String × Answer)},
      decodeAnswers t qs = .ok as → as.map Prod.fst = qs.map Prod.fst
  | [], as, h => by
      rw [decodeAnswers] at h
      simp only [Except.ok.injEq] at h
      subst h
      rfl
  | (name, q) :: ps, as, h => by
      rw [decodeAnswers] at h
      cases ha : answerFor t name q with
      | error e => rw [ha] at h; exact absurd h (by simp)
      | ok a =>
          rw [ha] at h
          cases hr : decodeAnswers t ps with
          | error e => rw [hr] at h; exact absurd h (by simp)
          | ok rest =>
              rw [hr] at h
              simp only [Except.ok.injEq] at h
              subst h
              simp only [List.map_cons, decodeAnswers_names hr]

/-- **(c)** **A decoded reply answers exactly the asked names**: `decode` succeeds only on a reply whose answer names
are exactly the asked names (compared as sets, so in any order) and whose answers come back in the request's order. -/
theorem decode_ok_names {r : Request} {reply : Json} {answers : List (String × Answer)}
    (h : decode r reply = .ok answers) :
    ∃ t, answersOf reply = some t ∧ namesMatch (objectNames t) (Request.names r) = true ∧
      answers.map Prod.fst = Request.names r := by
  rw [decode] at h
  cases ha : answersOf reply with
  | none => rw [ha] at h; exact absurd h (by simp)
  | some t =>
      rw [ha] at h
      dsimp only at h
      by_cases hnm : namesMatch (objectNames t) (Request.names r) = true
      · rw [ite_eq_left hnm] at h
        exact ⟨t, rfl, hnm, decodeAnswers_names h⟩
      · rw [ite_eq_right hnm] at h
        exact absurd h (by simp)

/-- **(c)** The other half: a reply whose answer names are **not** exactly the asked names is never decoded —
whatever the answers hold, the decoder answers `DecodeError.names`. -/
theorem decode_names_mismatch {r : Request} {reply : Json} {t : SMap Json}
    (ha : answersOf reply = some t) (h : namesMatch (objectNames t) (Request.names r) = false) :
    decode r reply = .error DecodeError.names := by
  rw [decode, ha]
  dsimp only
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- **(b)** **A `noul` probability the number rule rejects makes `decode` fail**: the reply's `noul` answer to a
question of the request is read by `Permille.permilleOf`, and a number it refuses — a negative one, or one above 1 —
is `DecodeError.probability`, **never clamped** to 0 or 1000. -/
theorem decode_rejects_noul_probability {r : Request} {reply : Json}
    {t : SMap Json} {name i tf ff : String}
    {rest : List (String × Question)} {a : Json} {n : JsonNumber}
    (ha : answersOf reply = some t) (hm : namesMatch (objectNames t) (Request.names r) = true)
    (hqs : r.questions = (name, .noul i tf ff) :: rest) (hget : t.get? name = some a)
    (ht : hasType a "noul" = true) (hn : numberField? a "noul" = some n)
    (h : Permille.permilleOf n = none) :
    decode r reply = .error DecodeError.probability := by
  refine decode_answer_fails ha hm hqs ?_
  unfold answerFor
  rw [hget]
  simp only
  exact decodeNoul_probability ht hn h

/-- **(b)** **A choice entry the number rule rejects makes `decode` fail**: a reply whose `choice` answer offers the
two keys `a` and `b` and gives `a` a number `Permille.permilleOf` refuses does not decode — it is
`DecodeError.probability`, never a clamped entry, and the other entry's 1 cannot save it. -/
theorem decode_rejects_choice_probability {name i : String} {v : JsonNumber}
    (h : Permille.permilleOf v = none) :
    decode (oneRequest name (.choice i [("a", "A"), ("b", "B")]))
        (replyWith [(name, choiceJson "a" [("a", .num v), ("b", .num ⟨1, 0⟩)])])
      = .error DecodeError.probability := by
  have hq : (oneRequest name (.choice i [("a", "A"), ("b", "B")])).questions
      = ((name, .choice i [("a", "A"), ("b", "B")]) :: []) := rfl
  refine decode_answer_fails rfl (namesMatch_self [name]) hq ?_
  rw [answerFor_ofList_single]
  simp only [decodeAnswer]
  exact decodeChoice_probability h

/-! ## The judgment: the model's probability, or a failed call -/

/-- The answer stored under a name, if the name is one of the decoded answers. -/
def lookupAnswer : List (String × Answer) → String → Option Answer
  | [], _ => none
  | (n, a) :: rest, name => if n == name then some a else lookupAnswer rest name

/-- **`judgmentOf` — the decoding and a question's name read as a `Judge.Judgment`** (decision 0026): a decoded
`noul` answer `p` is `.answer p`; **everything else** — a decode error, a name the reply does not answer, a `choice`
or a `score` answer — is `.failed`, which is an ERROR and never an answer. Fail closed. -/
def judgmentOf (answers : Except DecodeError (List (String × Answer))) (name : String) : Judge.Judgment :=
  match answers with
  | .error _ => .failed
  | .ok as =>
      match lookupAnswer as name with
      | some (.noul p) => .answer p
      | _ => .failed

/-- **`judge` — the wire call as a judgment**: decode the reply, then read one question's answer out of it. -/
def judge (r : Request) (reply : Json) (name : String) : Judge.Judgment :=
  judgmentOf (decode r reply) name

/-- A decoded reply's judgment, unfolded: the lookup's `noul` is the only answer. -/
theorem judgmentOf_ok (as : List (String × Answer)) (name : String) :
    judgmentOf (.ok as) name =
      (match lookupAnswer as name with
       | some (.noul p) => Judge.Judgment.answer p
       | _ => Judge.Judgment.failed) := rfl

/-- **(d)** **A decode error is `failed`**, whatever the error and whatever the name: a call that could not be read is
an error and never an answer (fail closed). -/
theorem judgmentOf_error (e : DecodeError) (name : String) : judgmentOf (.error e) name = .failed := rfl

/-- **(d)** **An absent name is `failed`**: a reply that does not answer the question has no probability to report. -/
theorem judgmentOf_absent {as : List (String × Answer)} {name : String}
    (h : lookupAnswer as name = none) : judgmentOf (.ok as) name = .failed := by
  rw [judgmentOf_ok, h]

/-- **(d)** **A `choice` answer is `failed`**: an answer that names an option is not a yes-probability, so the
judgment of it is an error, never an answer. -/
theorem judgmentOf_choice {as : List (String × Answer)} {name key : String} {ps : List (String × Nat)}
    (h : lookupAnswer as name = some (.choice key ps)) : judgmentOf (.ok as) name = .failed := by
  rw [judgmentOf_ok, h]

/-- **(d)** **A `score` answer is `failed`**: a position on a scale is not a yes-probability. -/
theorem judgmentOf_score {as : List (String × Answer)} {name : String} {ps : List Nat}
    (h : lookupAnswer as name = some (.score ps)) : judgmentOf (.ok as) name = .failed := by
  rw [judgmentOf_ok, h]

/-- **(d)** **`answer p` exactly for a decoded `noul` answer `p`**: the judgment of a **decoded** reply's answers is
`.answer p` if and only if those answers hold a `noul` read as `p` under the name — no `choice` and no `score` is ever
an answer. (The error half is `judgmentOf_error`: a decode error is never an answer.) -/
theorem judgmentOf_answer_iff {as : List (String × Answer)} {name : String} {p : Nat} :
    judgmentOf (.ok as) name = .answer p ↔ lookupAnswer as name = some (.noul p) := by
  rw [judgmentOf_ok]
  cases h : lookupAnswer as name with
  | none => simp
  | some a => cases a <;> simp

/-- **(d)** **Nothing but a decoded `noul` is ever an answer**: a decoded reply's judgment is not `failed` exactly
when the reply answers that name with a `noul`, so a `choice`, a `score` and an absent name are all errors. -/
theorem judgmentOf_ne_failed {as : List (String × Answer)} {name : String} :
    judgmentOf (.ok as) name ≠ .failed ↔ ∃ p, lookupAnswer as name = some (.noul p) := by
  rw [judgmentOf_ok]
  cases h : lookupAnswer as name with
  | none => simp
  | some a => cases a <;> simp

/-- **(d)** **A call that did not decode is never an answer**: `judge` of a failing decode is `.failed`, whatever the
error. -/
theorem judge_failed_of_error {r : Request} {reply : Json} {name : String} {e : DecodeError}
    (h : decode r reply = .error e) : judge r reply name = .failed := by
  unfold judge
  rw [h]
  rfl

/-- **(d)** **A name the reply does not answer is never an answer**: a reply that decodes to answers holding no
`noul` under the name — absent, or another type — is `failed`. -/
theorem judge_failed_of_not_noul {r : Request} {reply : Json} {as : List (String × Answer)} {name : String}
    (hdec : decode r reply = .ok as) (h : ∀ p, lookupAnswer as name ≠ some (.noul p)) :
    judge r reply name = .failed := by
  unfold judge
  rw [hdec]
  by_cases hf : judgmentOf (.ok as) name = .failed
  · exact hf
  · obtain ⟨p, hp⟩ := judgmentOf_ne_failed.mp hf
    exact absurd hp (h p)

/-- **The lookup finds an answer that is there** (the names being distinct): reading a name off the decoded answers
gives the answer under it, not another. -/
theorem lookupAnswer_some_of_mem :
    ∀ {as : List (String × Answer)} {name : String} {a : Answer},
      (as.map Prod.fst).Nodup → (name, a) ∈ as → lookupAnswer as name = some a
  | [], _, _, _, h => absurd h (by simp)
  | (n, b) :: rest, name, a, hnodup, h => by
      have hnd : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
      rcases List.mem_cons.mp h with heq | htail
      · obtain ⟨rfl, rfl⟩ := heq
        rw [lookupAnswer]
        simp
      · by_cases hbn : n = name
        · exfalso
          have hmem : name ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(name, a), htail, rfl⟩
          exact (List.nodup_cons.mp hnodup).1 (hbn ▸ hmem)
        · have hbe : (n == name) = false := by simpa using hbn
          rw [lookupAnswer, hbe]
          exact lookupAnswer_some_of_mem hnd htail

/-- **A successful decode judges its `noul` answer**: for a reply that decodes to answers holding `noul p` under the
name, the judgment of that name is `.answer p`. -/
theorem judge_answer_of_decode {r : Request} {reply : Json} {as : List (String × Answer)}
    {name : String} {p : Nat} (hdec : decode r reply = .ok as)
    (hnd : (as.map Prod.fst).Nodup) (h : (name, .noul p) ∈ as) : judge r reply name = .answer p := by
  unfold judge
  rw [hdec]
  exact judgmentOf_answer_iff.mpr (lookupAnswer_some_of_mem hnd h)

/-! ## Concrete replies, built by name: the witnesses live here -/

/-- A question and the two criteria of the wire, as `oneRequest` asks it. -/
def askNoul : Request := oneRequest "is_bug" (.noul "Is it a defect?" "broken behaviour" "a question")

/-- A `choice` question over two offered keys. -/
def askChoice : Request := oneRequest "team" (.choice "Which team?" [("payments", "money"), ("frontend", "rendering")])

/-- A `score` question over three labels. -/
def askScore : Request := oneRequest "urgency" (.score "How urgent?" ["low", "middle", "high"])

/-- **A number the number rule refuses**: the negative mantissa `-1`, which is no probability. -/
def notProbability : JsonNumber := ⟨-1, 0⟩

/-- **A number the number rule refuses**: 1.5, above a whole. -/
def aboveOne : JsonNumber := ⟨15, 1⟩

/-- The rule refuses the negative mantissa `-1`: it is not a probability. -/
theorem notProbability_refused : Permille.permilleOf notProbability = none := by decide
/-- The rule refuses 1.5: a number above a whole is not a probability, and it is not clamped to a whole. -/
theorem aboveOne_refused : Permille.permilleOf aboveOne = none := by decide

/-! ### Witnesses for the hypotheses above -/

/-! ### The parameterised lemmas at concrete values

The lemmas below (`toJson_type` and its siblings, `namesMatch_self`, `get_ofList_single`,
`answerFor_ofList_single`, `map_fst_questionsOf`, `judgmentOf_ok`, `judgmentOf_error`) take parameters and no
hypothesis; each is shown here at concrete values, so none of them is vacuous in the way an unreachable hypothesis
would make it. -/

/-- `toJson_type` at a concrete `noul` question: its wire object names the type `noul`. -/
theorem toJson_type_witness :
    (Question.noul "Is it a defect?" "broken behaviour" "a question").toJson.getObjVal? "type"
      = .ok (.str "noul") := Question.toJson_type _

/-- `toJson_instructions` and `toJson_criteria` at the same concrete question. -/
theorem toJson_instructions_witness :
    (Question.noul "Is it a defect?" "broken behaviour" "a question").toJson.getObjVal? "instructions"
        = .ok (.str "Is it a defect?") ∧
      (Question.noul "Is it a defect?" "broken behaviour" "a question").toJson.getObjVal? "criteria"
        = .ok (Json.mkObj [("true", .str "broken behaviour"), ("false", .str "a question")]) :=
  ⟨Question.toJson_instructions _, Question.toJson_criteria _⟩

/-- `Request.toJson_questions`, `toJson_model` and `toJson_state` at the one-question request. -/
theorem toJson_questions_witness :
    askNoul.toJson.getObjVal? "model" = .ok (.str "m") ∧
      askNoul.toJson.getObjVal? "state" = .ok (Json.mkObj []) ∧
      (askNoul.toJson.getObjVal? "questions").toOption.isSome = true :=
  ⟨rfl, rfl, rfl⟩

/-- `map_fst_questionsOf` at the one-question request: the members it writes are exactly that one name. -/
theorem map_fst_questionsOf_witness : (Request.questionsOf askNoul).map Prod.fst = ["is_bug"] := rfl

/-- `namesMatch_self` and `namesMatch_comm` at concrete two-name lists, in the two orders. -/
theorem namesMatch_self_comm_witness :
    namesMatch ["is_bug", "team"] ["is_bug", "team"] = true ∧
      namesMatch ["is_bug", "team"] ["team", "is_bug"] = true :=
  ⟨namesMatch_self ["is_bug", "team"], namesMatch_comm.symm.trans (namesMatch_self ["team", "is_bug"])⟩

/-- `get_ofList_single` and `answerFor_ofList_single` at a concrete one-member reply's object. -/
theorem answerFor_ofList_single_witness :
    (SMap.ofList [("is_bug", noulJson ⟨96, 2⟩)]).get? "is_bug" = some (noulJson ⟨96, 2⟩) ∧
      answerFor (SMap.ofList [("is_bug", noulJson ⟨96, 2⟩)]) "is_bug" (.noul "i" "t" "f")
        = .ok (Answer.noul 960) :=
  ⟨get_ofList_single "is_bug" _, answerFor_ofList_single "is_bug" _ _⟩

/-- `judgmentOf_ok` and `judgmentOf_error` at a concrete decoded answer and at a concrete error. -/
theorem judgmentOf_ok_error_witness :
    judgmentOf (.ok [("is_bug", Answer.noul 960)]) "is_bug" = .answer 960 ∧
      judgmentOf (.error DecodeError.names) "is_bug" = .failed :=
  ⟨judgmentOf_ok [("is_bug", Answer.noul 960)] "is_bug", judgmentOf_error DecodeError.names "is_bug"⟩

/-- A witness that `Request.questions_get`'s hypotheses can hold: a one-question request (whose single name is of
course distinct), and its question is found in its `questions` object under that name. -/
theorem questions_get_witness :
    ∃ (r : Request) (name : String) (q : Question), (Request.names r).Nodup ∧ (name, q) ∈ r.questions ∧
      (Request.questionsJson r).getObjVal? name = .ok q.toJson := by
  refine ⟨askNoul, "is_bug", .noul "Is it a defect?" "broken behaviour" "a question", by decide, ?_, ?_⟩
  · exact List.mem_cons_self ..
  · exact Request.questions_get (by decide) (List.mem_cons_self ..)

/-- A witness that `namesMatch_true`'s hypothesis can hold: the two names of a two-question request, written in the
order the two objects happen to sort them, match — so the theorem's two inclusions are met at concrete names. -/
theorem namesMatch_true_witness :
    namesMatch ["is_bug", "team"] ["team", "is_bug"] = true ∧
      (∀ k ∈ ["is_bug", "team"], k ∈ ["team", "is_bug"]) ∧
      (∀ k ∈ ["team", "is_bug"], k ∈ ["is_bug", "team"]) := by
  have h : namesMatch ["is_bug", "team"] ["team", "is_bug"] = true := by
    rw [namesMatch_comm]; exact namesMatch_self ["team", "is_bug"]
  exact ⟨h, (namesMatch_true h).1, (namesMatch_true h).2⟩

/-- A witness that `toJson_carries_question`'s hypotheses can hold: the one-question request asks one distinct name,
and its question is carried under it with its type. -/
theorem toJson_carries_question_witness :
    (Request.names askNoul).Nodup ∧ (("is_bug", Question.noul "Is it a defect?" "broken behaviour" "a question")
      ∈ askNoul.questions) ∧
      (Request.questionsJson askNoul).getObjVal? "is_bug"
        = .ok (Question.noul "Is it a defect?" "broken behaviour" "a question").toJson :=
  ⟨by decide, List.mem_cons_self .., (Request.toJson_carries_question (by decide) (List.mem_cons_self ..)).1⟩

/-- A witness that `decodeAnswers_names`'s hypothesis can hold: one `noul` answer under one asked name decodes, and
the decoded answer carries exactly that name. -/
theorem decodeAnswers_names_witness :
    decodeAnswers (SMap.ofList [("is_bug", noulJson ⟨96, 2⟩)]) [("is_bug", .noul "i" "t" "f")]
        = .ok [("is_bug", Answer.noul 960)] ∧
      ([("is_bug", Answer.noul 960)].map Prod.fst) = ["is_bug"] :=
  ⟨rfl, rfl⟩

/-- A witness that `readProbabilities_none`'s hypotheses can hold: the first of two probabilities is a number the
rule refuses, and the reading fails with `DecodeError.probability`. -/
theorem readProbabilities_none_witness :
    (SMap.ofList [("a", Json.num notProbability), ("b", Json.num ⟨22, 2⟩)]).get? "a"
        = some (.num notProbability) ∧
      readProbabilities ["a", "b"]
        (SMap.ofList [("a", Json.num notProbability), ("b", Json.num ⟨22, 2⟩)])
        = .error DecodeError.probability :=
  ⟨rfl, readProbabilities_none rfl notProbability_refused⟩

/-- A witness that `readProbabilities_absent`'s hypothesis can hold: a probability map that has no `a`, and the
reading fails with `DecodeError.shape` (no zero is invented). -/
theorem readProbabilities_absent_witness :
    (SMap.ofList [("b", Json.num ⟨22, 2⟩)]).get? "a" = none ∧
      readProbabilities ["a"]
        (SMap.ofList [("b", Json.num ⟨22, 2⟩)]) = .error DecodeError.shape :=
  ⟨rfl, readProbabilities_absent rfl⟩

/-- A witness that `decodeNoul_probability`'s hypotheses can hold: a `noul` answer carrying -1 does not decode. -/
theorem decodeNoul_probability_witness :
    hasType (noulJson notProbability) "noul" = true ∧
      numberField? (noulJson notProbability) "noul" = some notProbability ∧
      decodeNoul (noulJson notProbability) = .error DecodeError.probability :=
  ⟨rfl, rfl, decodeNoul_probability rfl rfl notProbability_refused⟩

/-- A witness that `decodeChoice_key`'s hypotheses can hold: a `choice` answer naming `account` when only `payments`
and `frontend` were offered is `DecodeError.key`. -/
theorem decodeChoice_key_witness :
    hasType (choiceJson "account" [("payments", .num ⟨78, 2⟩), ("frontend", .num ⟨22, 2⟩)]) "choice" = true ∧
      stringField? (choiceJson "account" [("payments", .num ⟨78, 2⟩), ("frontend", .num ⟨22, 2⟩)]) "choice"
        = some "account" ∧
      decodeChoice [("payments", "money"), ("frontend", "rendering")]
        (choiceJson "account" [("payments", .num ⟨78, 2⟩), ("frontend", .num ⟨22, 2⟩)])
        = .error DecodeError.key :=
  ⟨rfl, rfl,
   decodeChoice_key rfl rfl rfl (by decide)⟩

/-- A witness that `decodeChoice_probability`'s hypothesis can hold: the number 1.5 is `none` and a `choice` answer
carrying it for the offered key `a` does not decode. -/
theorem decodeChoice_probability_witness :
    Permille.permilleOf aboveOne = none ∧
      decodeChoice [("a", "A"), ("b", "B")] (choiceJson "a" [("a", .num aboveOne), ("b", .num ⟨1, 0⟩)])
        = .error DecodeError.probability :=
  ⟨aboveOne_refused, decodeChoice_probability aboveOne_refused⟩

/-- A witness that `decodeScore_count`'s example is a real mismatch: three labels are asked, two probability entries are
given, and the decoding answers `DecodeError.count`. -/
theorem decodeScore_count_witness :
    (indexNames ["low", "middle", "high"].length) = ["0", "1", "2"] ∧
      decodeScore ["low", "middle", "high"] (scoreJson [("0", .num ⟨0, 0⟩), ("1", .num ⟨1, 0⟩)])
        = .error DecodeError.count :=
  ⟨rfl, decodeScore_count⟩

/-- A witness that `decodeAnswer_noul_wrongType`'s hypothesis can hold: a `choice` answer given to a `noul` question
is `DecodeError.wrongType`, never a probability. -/
theorem decodeAnswer_noul_wrongType_witness :
    hasType (choiceJson "payments" [("payments", .num ⟨78, 2⟩)]) "noul" = false ∧
      decodeAnswer (.noul "Is it a defect?" "broken behaviour" "a question")
        (choiceJson "payments" [("payments", .num ⟨78, 2⟩)]) = .error DecodeError.wrongType :=
  ⟨rfl, decodeAnswer_noul_wrongType rfl⟩

/-- A witness that `decodeAnswer_choice_wrongType`'s hypothesis can hold: a `noul` answer given to a `choice`
question is `DecodeError.wrongType`. -/
theorem decodeAnswer_choice_wrongType_witness :
    hasType (noulJson ⟨96, 2⟩) "choice" = false ∧
      decodeAnswer (.choice "Which team?" [("payments", "money")]) (noulJson ⟨96, 2⟩)
        = .error DecodeError.wrongType :=
  ⟨rfl, decodeAnswer_choice_wrongType rfl⟩

/-- A witness that `decodeAnswers_head`'s hypothesis can hold: a missing answer stops the reading at the first
question. -/
theorem decodeAnswers_head_witness :
    answerFor (SMap.ofList (α := Json) []) "is_bug"
        (.noul "i" "t" "f") = .error DecodeError.absent ∧
      decodeAnswers (SMap.ofList (α := Json) [])
        [("is_bug", .noul "i" "t" "f")] = .error DecodeError.absent :=
  ⟨rfl, decodeAnswers_head rfl⟩

/-- A witness that `decode_answer_fails`'s hypotheses can hold: the one-question request and the reply that answers
it with -1 where a probability belongs; `decode` fails with that answer's error, never with a default. -/
theorem decode_answer_fails_witness :
    answersOf (replyWith [("is_bug", noulJson notProbability)])
        = some (SMap.ofList [("is_bug", noulJson notProbability)]) ∧
      namesMatch (objectNames (SMap.ofList [("is_bug", noulJson notProbability)]))
        (Request.names askNoul) = true ∧
      answerFor (SMap.ofList [("is_bug", noulJson notProbability)]) "is_bug"
        (.noul "Is it a defect?" "broken behaviour" "a question") = .error DecodeError.probability ∧
      decode askNoul (replyWith [("is_bug", noulJson notProbability)])
        = .error DecodeError.probability := by
  refine ⟨rfl, namesMatch_self ["is_bug"], ?_, decode_answer_fails rfl (namesMatch_self ["is_bug"]) rfl ?_⟩
  · rw [answerFor_ofList_single]
    simp only [decodeAnswer]
    exact decodeNoul_probability rfl rfl notProbability_refused
  · rw [answerFor_ofList_single]
    simp only [decodeAnswer]
    exact decodeNoul_probability rfl rfl notProbability_refused

/-- A witness that `decode_names_mismatch`'s hypotheses can hold: a reply answering `is_bug` to a request that also
asks `team` does not match. -/
theorem decode_names_mismatch_witness :
    ∃ (r : Request) (reply : Json) (t : SMap Json),
      answersOf reply = some t ∧ namesMatch (objectNames t) (Request.names r) = false ∧
        decode r reply = .error DecodeError.names := by
  refine ⟨⟨"m", .mkObj [], [("is_bug", .noul "i" "t" "f"), ("team", .choice "c" [("payments", "p")])]⟩,
    replyWith [("is_bug", noulJson ⟨96, 2⟩)],
    SMap.ofList [("is_bug", noulJson ⟨96, 2⟩)], rfl, by decide, ?_⟩
  exact decode_names_mismatch rfl (by decide)

/-- A witness that `decode_rejects_noul_probability`'s hypotheses can hold. -/
theorem decode_rejects_noul_probability_witness :
    decode askNoul (replyWith [("is_bug", noulJson notProbability)]) = .error DecodeError.probability :=
  decode_rejects_noul_probability rfl (namesMatch_self ["is_bug"]) rfl rfl rfl rfl notProbability_refused

/-- A witness that `decode_rejects_choice_probability`'s hypothesis can hold: a `choice` answer whose `a` probability
is 1.5 — a number above a whole — does not decode. -/
theorem decode_rejects_choice_probability_witness :
    Permille.permilleOf aboveOne = none ∧
      decode (oneRequest "team" (.choice "Which team?" [("a", "A"), ("b", "B")]))
        (replyWith [("team", choiceJson "a" [("a", .num aboveOne), ("b", .num ⟨1, 0⟩)])])
      = .error DecodeError.probability :=
  ⟨aboveOne_refused, decode_rejects_choice_probability aboveOne_refused⟩

/-- A witness that `judgmentOf_absent`'s hypothesis can hold: a reply answering `is_bug` says nothing about `team`. -/
theorem judgmentOf_absent_witness :
    lookupAnswer [("is_bug", .noul 960)] "team" = none ∧
      judgmentOf (.ok [("is_bug", .noul 960)]) "team" = .failed :=
  ⟨by decide, judgmentOf_absent (by decide)⟩

/-- A witness that `judgmentOf_choice`'s hypothesis can hold: a decoded `choice` answer. -/
theorem judgmentOf_choice_witness :
    lookupAnswer [("team", .choice "payments" [("payments", 780)])] "team"
        = some (.choice "payments" [("payments", 780)]) ∧
      judgmentOf (.ok [("team", .choice "payments" [("payments", 780)])]) "team" = .failed :=
  ⟨rfl, judgmentOf_choice rfl⟩

/-- A witness that `judgmentOf_score`'s hypothesis can hold: a decoded `score` answer. -/
theorem judgmentOf_score_witness :
    lookupAnswer [("urgency", .score [0, 0, 1000])] "urgency" = some (.score [0, 0, 1000]) ∧
      judgmentOf (.ok [("urgency", .score [0, 0, 1000])]) "urgency" = .failed :=
  ⟨rfl, judgmentOf_score rfl⟩

/-- A witness that `judgmentOf_answer_iff`'s two sides can be met: the decoded `noul` 960 is an answer, and its name
is found in the answers. -/
theorem judgmentOf_answer_iff_witness :
    judgmentOf (.ok [("is_bug", Answer.noul 960)]) "is_bug" = .answer 960 ∧
      lookupAnswer [("is_bug", Answer.noul 960)] "is_bug" = some (.noul 960) :=
  ⟨judgmentOf_answer_iff.mpr rfl, rfl⟩

/-- A witness that `lookupAnswer_some_of_mem`'s hypotheses can hold: two distinctly named answers, and the second is
found under its own name. -/
theorem lookupAnswer_some_of_mem_witness :
    (([("is_bug", Answer.noul 960), ("team", Answer.choice "payments" [])].map Prod.fst)).Nodup ∧
      lookupAnswer [("is_bug", Answer.noul 960), ("team", Answer.choice "payments" [])] "team"
        = some (Answer.choice "payments" []) :=
  ⟨by decide, lookupAnswer_some_of_mem (by decide) (by simp)⟩

/-! ## (e) The live call of 2026-11-08, decoded -/

/-- The live request of 2026-11-08: the checkout ticket, the `is_bug` noul, the `team` choice and the `urgency`
score, exactly as they were sent to `POST https://openrouter.ai/api/alpha/decisions`. -/
def liveRequest : Request where
  model := "typesafe/jev-1.14"
  state := Json.mkObj
    [ ("customer_tier", .str "enterprise")
    , ("ticket", .str "My checkout page shows a blank screen after I click Pay.") ]
  questions :=
    [ ("is_bug",
        .noul "Is the customer reporting a software defect?"
          "The customer describes broken or unexpected product behavior."
          "The customer is asking a question or requesting a feature.")
    , ("team",
        .choice "Which team should own this ticket?"
          [ ("payments", "Checkout, billing, or payment processing issues.")
          , ("frontend", "Rendering, layout, or browser compatibility issues.")
          , ("account", "Login, permissions, or profile issues.") ])
    , ("urgency",
        .score "How urgent is this ticket?"
          [ "Can wait for the next release", "Should be fixed this week", "Blocking revenue right now" ]) ]

/-- The live response of 2026-11-08, hand built as a `Json` value: the answers under `answers`, each with the
model's `probabilities`, and the `id`, `provider` and `usage` fields the endpoint also returns (which this contract
neither needs nor reads). -/
def liveReply : Json :=
  Json.mkObj
    [ ("id", .str "gen-dec-1790015143-AIaTutprXsJ5EwohRSjb")
    , ("model", .str "typesafe/jev-1.13-20260917")
    , ("provider", .str "TypeSafe")
    , ("answers",
        Json.mkObj
          [ ("is_bug", Json.mkObj [("type", .str "noul"), ("noul", .num ⟨96, 2⟩)])
          , ("team",
              Json.mkObj
                [ ("type", .str "choice")
                , ("choice", .str "payments")
                , ("confidence", .num ⟨67, 2⟩)
                , ("probabilities",
                    Json.mkObj
                      [ ("payments", .num ⟨78, 2⟩), ("frontend", .num ⟨22, 2⟩), ("account", .num ⟨0, 0⟩) ]) ])
          , ("urgency",
              Json.mkObj
                [ ("type", .str "score")
                , ("score", .num ⟨199, 2⟩)
                , ("confidence", .num ⟨99, 2⟩)
                , ("probabilities",
                    Json.mkObj [ ("0", .num ⟨0, 0⟩), ("1", .num ⟨0, 0⟩), ("2", .num ⟨1, 0⟩) ])
                , ("legend",
                    Json.mkObj
                      [ ("0", .str "Can wait for the next release")
                      , ("1", .str "Should be fixed this week")
                      , ("2", .str "Blocking revenue right now") ]) ]) ])
    , ("usage",
        Json.mkObj
          [ ("input_tokens", .num ⟨476, 0⟩), ("output_tokens", .num ⟨70, 0⟩), ("cost", .num ⟨19992, 8⟩) ]) ]

/-- **(e)** **The live response decodes, and decodes to what it says.** For the live request above, the live response
of 2026-11-08 reads as three answers, in the request's order: `is_bug` a `noul` of **960** permille (the model's
0.96), `team` the choice **payments** with 780, 220 and 0, and `urgency` a score of **0, 0, 1000**. Hand built as a
`Json` value and read by `rfl`: no parser and no native evaluation take part. -/
theorem live :
    decode liveRequest liveReply = .ok
      [ ("is_bug", .noul 960)
      , ("team", .choice "payments" [("payments", 780), ("frontend", 220), ("account", 0)])
      , ("urgency", .score [0, 0, 1000]) ] := rfl

/-- **(e)** The live request goes out with the endpoint's model name, and asks its three questions in order, under
their names. -/
theorem live_toJson :
    liveRequest.toJson.getObjVal? "model" = .ok (.str "typesafe/jev-1.14") ∧
      Request.names liveRequest = ["is_bug", "team", "urgency"] := ⟨rfl, rfl⟩

/-- **(e)** **The live call judges**: the `noul` answer of the live response is `.answer 960` for `is_bug`, and the two
answers that are no yes-probability are `.failed` (`(d)`), never an answer. -/
theorem live_judge :
    judge liveRequest liveReply "is_bug" = .answer 960 ∧
      judge liveRequest liveReply "team" = .failed ∧
      judge liveRequest liveReply "urgency" = .failed := ⟨rfl, rfl, rfl⟩

/-- **(e)** read through `(c)`: the live reply's names are exactly the live request's names, and the decoding hands
the answers back in the request's order. -/
theorem live_names :
    ∃ t, answersOf liveReply = some t ∧ namesMatch (objectNames t) (Request.names liveRequest) = true ∧
      ([("is_bug", Answer.noul 960),
        ("team", Answer.choice "payments" [("payments", 780), ("frontend", 220), ("account", 0)]),
        ("urgency", Answer.score [0, 0, 1000])] : List (String × Answer)).map Prod.fst
        = Request.names liveRequest :=
  decode_ok_names live

/-- **(c)**, one concrete example of the set comparison: a reply whose two answers come in the **reverse** of the
request's order decodes to the same two answers, **in the request's order** — the map's sorting is never the asker's
order. (The general statement is `decode_ok_names`.) -/
theorem decode_order_insensitive :
    decode ⟨"m", Json.mkObj [], [("is_bug", .noul "i" "t" "f"), ("team", .choice "c" [("payments", "p")])]⟩
        (replyWith [("team", choiceJson "payments" [("payments", .num ⟨78, 2⟩)]),
          ("is_bug", noulJson ⟨96, 2⟩)])
      = .ok [("is_bug", Answer.noul 960), ("team", Answer.choice "payments" [("payments", 780)])] := rfl

/-- **The two ends of the scale decode as they print**: a `noul` answer printed `0` is `.noul 0`, one printed `1` is
`.noul 1000`, and one printed `0.96` is `.noul 960` — the number rule reads the permille, whatever spelling the
endpoint chose. -/
theorem decode_noul_ends :
    decode askNoul (replyWith [("is_bug", noulJson 0)]) = .ok [("is_bug", Answer.noul 0)] ∧
      decode askNoul (replyWith [("is_bug", noulJson 1)]) = .ok [("is_bug", Answer.noul 1000)] ∧
      decode askNoul (replyWith [("is_bug", noulJson ⟨96, 2⟩)]) = .ok [("is_bug", Answer.noul 960)] :=
  ⟨rfl, rfl, rfl⟩

/-- Beside `decode_noul_ends`: the same three replies judged, so the example is a judgment and not only a decode. -/
theorem decode_noul_ends_witness :
    judge askNoul (replyWith [("is_bug", noulJson 0)]) "is_bug" = .answer 0 ∧
      judge askNoul (replyWith [("is_bug", noulJson 1)]) "is_bug" = .answer 1000 ∧
      judge askNoul (replyWith [("is_bug", noulJson ⟨96, 2⟩)]) "is_bug" = .answer 960 :=
  ⟨rfl, rfl, rfl⟩

/-- A witness that `judge_answer_of_decode`'s hypotheses can hold: the live call's `is_bug` answer. -/
theorem judge_answer_of_decode_witness :
    decode liveRequest liveReply = .ok
        [ ("is_bug", Answer.noul 960)
        , ("team", Answer.choice "payments" [("payments", 780), ("frontend", 220), ("account", 0)])
        , ("urgency", Answer.score [0, 0, 1000]) ] ∧
      judge liveRequest liveReply "is_bug" = .answer 960 :=
  ⟨live, live_judge.1⟩

/-- A witness that `judge_failed_of_error`'s hypothesis can hold: a reply carrying -1 in its `noul` answer does not
decode, so its judgment is `.failed`. -/
theorem judge_failed_of_error_witness :
    judge askNoul (replyWith [("is_bug", noulJson notProbability)]) "is_bug" = .failed :=
  judge_failed_of_error
    (decode_rejects_noul_probability rfl (namesMatch_self ["is_bug"]) rfl rfl rfl rfl notProbability_refused)

/-- A witness that `judge_failed_of_not_noul`'s hypotheses can hold: the live reply decodes, and it answers nothing
that is no `noul` under `team` — so the judgment of it is `.failed`, never an answer. -/
theorem judge_failed_of_not_noul_witness :
    judge liveRequest liveReply "team" = .failed :=
  judge_failed_of_not_noul live (fun p hp => by
    rw [show lookupAnswer _ "team" = some (Answer.choice "payments" [("payments", 780), ("frontend", 220),
      ("account", 0)]) from rfl] at hp
    exact Answer.noConfusion (Option.some.inj hp))



/-- **A reply with no `answers` object does not decode**: `DecodeError.notObject` — there is nothing to read, so
there is no answer and no default. -/
theorem decode_notObject {r : Request} {reply : Json} (h : answersOf reply = none) :
    decode r reply = .error DecodeError.notObject := by
  rw [decode, h]

/-- **A witness that `decode_notObject`'s hypothesis can hold**: an object with no `answers` key, and a list where an
object belongs. -/
theorem decode_notObject_witness :
    answersOf (Json.mkObj []) = none ∧ answersOf (.arr #[]) = none ∧
      decode askNoul (Json.mkObj []) = .error DecodeError.notObject :=
  ⟨rfl, rfl, decode_notObject rfl⟩

/-- **A witness that `decode_ok_names`' hypothesis can hold**: the live response decodes, and the names it answers are
exactly the asked ones. -/
theorem decode_ok_names_witness :
    ∃ t, answersOf liveReply = some t ∧ namesMatch (objectNames t) (Request.names liveRequest) = true :=
  ⟨_, rfl, rfl⟩

/-- **A witness that `judgmentOf_ne_failed`'s claim can be met on both sides**: for the decoded answer `noul 960`
under `is_bug`, the judgment is not `failed` and a `noul` is found under the name; for `team` it is `failed`. -/
theorem judgmentOf_ne_failed_witness :
    judgmentOf (.ok [("is_bug", Answer.noul 960)]) "is_bug" ≠ Judge.Judgment.failed ∧
      (∃ p, lookupAnswer [("is_bug", Answer.noul 960)] "is_bug" = some (.noul p)) ∧
      judgmentOf (.ok [("is_bug", Answer.noul 960)]) "team" = Judge.Judgment.failed :=
  ⟨by decide, ⟨960, rfl⟩, judgmentOf_absent (by decide)⟩

/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

example : Question.typeName (.noul "Did the gate pass?" "yes" "no") = "noul" := by decide +kernel
example : Question.instructions (.noul "Did the gate pass?" "yes" "no") = "Did the gate pass?" := by decide +kernel
example : Request.names { model := "jev", state := "ok", questions := [("pass", .noul "ok?" "y" "n")] } = ["pass"] := by decide +kernel

end JudgeWire
end LungSpec
