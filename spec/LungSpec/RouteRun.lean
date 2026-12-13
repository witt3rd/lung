
import LungSpec.Route
import LungSpec.RouteQuestions
import LungSpec.JudgeWire
import LeanJson.Compat
/-! # RouteRun: `lung-agent route ITEM-JSON-FILE`, the router at claim time (decisions 0030 section 4 and 0034)

`LungSpec.Route` is the truth table (the judge's answers and the item's explicit values in, a class, a level and each
field's source out) and `LungSpec.RouteQuestions` is the wording of the two questions, as data. **This module is the
middle of the three**: the item as the pool's JSON carries it, the state the questions are asked about, the two questions
on `LungSpec.JudgeWire`'s wire, the judge's reply read back as `Route.Answers`, the registry a host's profile spells, and
the ONE JSON line the command prints.

* **The state is the item's own words and nothing else** (`stateOf`, `stateOf_shape`). `pool/enqueue` appends the
  harness's own clause (its `WORK DISCIPLINE: ...` text) to every intent; measured on 2026-11-10, the harness's prose
  inflates the score, so `intentOf` cuts the intent where that marker begins. The marker is OUR OWN format (`marker`) and
  the cut is ours (`before`), never a search of the item for words: the position of the marker decides, nothing is read.
* **The item's own fields win, each on its own** (`explicitOf`; the independence is `Route.decide_explicit_class_only` and
  `decide_explicit_level_only`). They are the item's `route_class` and `route_reasoning` — NOT its `class`, which in the
  pool is the WORK class of a backlog item (`docs`, `impl`, `spec`, `scout`) and a different vocabulary. A name either
  ladder does not hold is a REFUSAL (`explicitOf`'s error), never read as absent: a name that is not a value is not a
  value.
* **A failed judgement is the configured default** (`answersOf_none`, and `Route.decide_class_failed`): a reply that does
  not decode, an absent answer, an answer of another type and a probability list of the wrong length each leave that
  field's judgement `none`, which is decision 0026's ERROR and never an answer.
* **The line** (`line`, and `json_shape` for its six members) names the decided class, the decided level, the route's
  model and reasoning parameter, and where each field came from (`sourceName`: `item`, `router`, `default`).
  `LungSpec.CliPlan.routeSay` is the command's output and `impl/Lung/Route.lean` is the I/O (the profile, the item, the
  call).

What is **not** proved here: that the endpoint answers, that its probabilities are calibrated (`LungSpec.JudgeWire` says
that for itself), that a host's profile holds the registry its `classes` object claims (`impl/Lung/Route.lean` reads it,
and `registryOf` asks it for the pairs of the two ladders and nothing else), and that what `pool/claim` runs is this
check (`scripts/test_route.sh` is the boundary check). Pure: no I/O, no float, no
heuristic, no numeric limit. -/
namespace LungSpec
namespace RouteRun
open LeanJson.Compat

/-! ## The item's own words: the intent, without the harness's clause -/

/-- **The harness's marker**: the clause `pool/enqueue` appends to every item's intent begins with this text (that
script's `DISC`). One string, written here and cut by `before`: the pool writes it and this reads it, so the two are a
format of ours, not a reading of prose. -/
def marker : String := " WORK DISCIPLINE:"

/-- **The marker is not empty**: the hypothesis of `before_noOccurs`, met by the text the pool writes. -/
theorem marker_ne_nil : marker.toList ≠ [] := by decide

/-- **`a` begins `b`**: our own predicate (not the library's), so the theorems below are inductions over a definition
that is ours. `startsWith_iff` says it exactly. -/
def Pre : List Char → List Char → Prop := fun a b => ∃ t, b = a ++ t

/-- **Every list begins itself**: the hypothesis of `before_prefix`'s base case. -/
theorem pre_refl (a : List Char) : Pre a a := ⟨[], by simp⟩

/-- **A common head keeps the prefix**: the step `before_prefix` takes, character by character. -/
theorem pre_cons {c : Char} {a b : List Char} (h : Pre a b) : Pre (c :: a) (c :: b) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [ht]; rfl⟩

/-- **An occurrence of the marker inside a text**: `p ++ sep ++ q`. It is the shape `before` leaves none of
(`before_noOccurs`), so a marker inside a text is exactly what the cut removes. -/
def Occurs (sep cs : List Char) : Prop := ∃ p q, cs = p ++ sep ++ q

/-- **The empty text holds no occurrence of a non-empty `sep`**: the base case of `before_noOccurs`. -/
theorem not_occurs_nil {sep : List Char} (hs : sep ≠ []) : ¬ Occurs sep [] := by
  rintro ⟨p, q, h⟩
  have hl : ([] : List Char).length = (p ++ sep ++ q).length := by rw [h]
  rw [List.length_nil, List.length_append, List.length_append] at hl
  exact hs (List.length_eq_zero_iff.mp (by omega))

/-- **Does the list `a` begin the list `b`?** A decision, so the cut below is code and not a search: character by
character, and the empty list begins everything. -/
def startsWith : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && startsWith as bs

/-- **`startsWith` is "is a prefix"**, exactly: it says `Pre`, a character by character comparison. -/
theorem startsWith_iff : ∀ (a b : List Char), startsWith a b = true ↔ Pre a b
  | [], b => ⟨fun _ => ⟨b, by simp⟩, fun _ => rfl⟩
  | a :: as, [] => by simp [startsWith, Pre]
  | a :: as, b :: bs => by
    show ((a == b) && startsWith as bs) = true ↔ Pre (a :: as) (b :: bs)
    rw [Bool.and_eq_true, beq_iff_eq, startsWith_iff as bs, Pre]
    constructor
    · rintro ⟨h1, t, ht⟩
      exact ⟨t, by rw [ht, ← h1]; rfl⟩
    · rintro ⟨t, ht⟩
      cases t with
      | nil =>
        obtain ⟨h1, h2⟩ : b = a ∧ bs = as := by
          simpa only [List.append_nil, List.cons.injEq] using ht
        exact ⟨h1.symm, [], by rw [h2]; simp⟩
      | cons d ds =>
        obtain ⟨h1, h2⟩ : b = a ∧ bs = as ++ d :: ds := by
          simpa only [List.cons_append, List.cons.injEq] using ht
        exact ⟨h1.symm, d :: ds, h2⟩

/-- **A marker at the head is an occurrence**: what `before` stops on. -/
theorem startsWith_pre {sep x : List Char} (h : startsWith sep x = true) : Pre sep x :=
  (startsWith_iff sep x).mp h

/-- **A prefix of a text that begins with `sep` also begins with `sep`**: the step the cut's correctness needs. -/
theorem startsWith_mono {sep x y : List Char} (h : Pre x y) (hx : startsWith sep x = true) :
    startsWith sep y = true := by
  obtain ⟨t, ht⟩ := startsWith_pre hx
  obtain ⟨u, hu⟩ := h
  exact (startsWith_iff sep y).mpr ⟨t ++ u, by rw [hu, ht, List.append_assoc]⟩

/-- **The characters before `sep`**: the text cut where `sep` begins. What the three theorems below say of it: the result
is a prefix of the text (`before_prefix`), it is empty when `sep` begins at the head (`before_head`), it holds no `sep`
(`before_noOccurs`), and it is the whole text when `sep` begins nowhere (`before_none_eq`). A function of the text and of
the marker, and of nothing else. -/
def before (sep : List Char) : List Char → List Char
  | [] => []
  | c :: cs => if startsWith sep (c :: cs) then [] else c :: before sep cs

/-- **The result is a prefix of the text**: `before` never invents a character and never reorders one. -/
theorem before_prefix (sep : List Char) : ∀ cs : List Char, Pre (before sep cs) cs
  | [] => pre_refl []
  | c :: cs => by
    show Pre (if startsWith sep (c :: cs) then [] else c :: before sep cs) (c :: cs)
    split
    · exact ⟨c :: cs, by simp⟩
    · exact pre_cons (before_prefix sep cs)

/-- **The cut at a marker that begins at the head is empty**: an intent that opens with the harness's clause holds
nothing of the item's. -/
theorem before_head {sep cs : List Char} (h : startsWith sep cs = true) : before sep cs = [] := by
  cases cs with
  | nil => rw [show before sep [] = [] from rfl]
  | cons c cs =>
    have h' : before sep (c :: cs) = (if startsWith sep (c :: cs) then [] else c :: before sep cs) := rfl
    rw [h', ite_eq_left h]

/-- **No marker begins inside the result**, when the marker is not empty: nothing of the harness's own clause survives
the cut, and `before_prefix` says the rest of the text is dropped, never rewritten. -/
theorem before_noOccurs {sep : List Char} (hs : sep ≠ []) : ∀ cs : List Char, ¬ Occurs sep (before sep cs) := by
  intro cs
  induction cs with
  | nil => intro h; rw [show before sep [] = [] from rfl] at h; exact not_occurs_nil hs h
  | cons c cs ih =>
    by_cases hsw : startsWith sep (c :: cs) = true
    · have hb : before sep (c :: cs) = [] := before_head hsw
      rw [hb]
      exact not_occurs_nil hs
    · have hb : before sep (c :: cs) = c :: before sep cs := by
        have h' : before sep (c :: cs) = (if startsWith sep (c :: cs) then [] else c :: before sep cs) := rfl
        rw [h', ite_eq_right (by simpa using hsw)]
      rw [hb]
      rintro ⟨p, q, hpq⟩
      cases p with
      | nil =>
        have hs1 : startsWith sep (c :: before sep cs) = true :=
          (startsWith_iff sep _).mpr ⟨q, by rw [List.nil_append] at hpq; exact hpq⟩
        exact hsw (startsWith_mono (pre_cons (before_prefix sep cs)) hs1)
      | cons d p' =>
        obtain ⟨_, h2⟩ : c = d ∧ before sep cs = p' ++ sep ++ q := by
          simpa only [List.cons_append, List.cons.injEq] using hpq
        exact ih ⟨p', q, h2⟩

/-- **A text in which the marker begins nowhere is unchanged by the cut**: what makes an ordinary intent come through
whole. -/
theorem before_none_eq {sep : List Char} : ∀ cs : List Char, (¬ Occurs sep cs) → before sep cs = cs
  | [], _ => rfl
  | c :: cs, h => by
    have hhead : ¬ startsWith sep (c :: cs) = true := fun hh =>
      h ⟨[], (startsWith_pre hh).choose, by simpa using (startsWith_pre hh).choose_spec⟩
    have htail : ¬ Occurs sep cs := by
      rintro ⟨p, q, hpq⟩
      exact h ⟨c :: p, q, by rw [hpq]; rfl⟩
    have h' : before sep (c :: cs) = (if startsWith sep (c :: cs) then [] else c :: before sep cs) := rfl
    rw [h', ite_eq_right (by simpa using hhead), before_none_eq cs htail]

/-- **The item's own words**: the intent, cut where the harness's clause begins. What it returns is a prefix of the
intent (`intentOf_prefix`), holds no marker (`intentOf_noMarker`), and is the whole intent when the marker begins
nowhere (`intentOf_plain`). -/
def intentOf (s : String) : String := String.ofList (before marker.toList s.toList)

/-- **The item's own words are a prefix of the intent** the queue carries: `intentOf` cuts and does not rewrite. -/
theorem intentOf_prefix (s : String) : Pre (intentOf s).toList s.toList := by
  unfold intentOf
  rw [String.toList_ofList]
  exact before_prefix _ _

/-- **No harness clause survives**: what the decision model is shown holds no marker of the harness's own text (the
marker is not empty, `marker_ne_nil`). -/
theorem intentOf_noMarker (s : String) : ¬ Occurs marker.toList (intentOf s).toList := by
  unfold intentOf
  rw [String.toList_ofList]
  exact before_noOccurs marker_ne_nil _

/-- **An intent that carries no harness clause keeps its whole text**. -/
theorem intentOf_plain (s : String) (h : ¬ Occurs marker.toList s.toList) : intentOf s = s := by
  unfold intentOf
  rw [before_none_eq _ h, String.ofList_toList]

/-- **An intent that opens with the harness's clause is empty**: nothing of the item's own is invented for it. -/
theorem intentOf_head (s : String) (h : startsWith marker.toList s.toList = true) : intentOf s = "" := by
  have hb : before marker.toList s.toList = [] := before_head h
  unfold intentOf
  rw [hb]

/-- **A plain intent, shown**: an item the pool did not mark keeps its intent, so `intentOf` is not a cut that always
cuts. -/
theorem intentOf_plain_witness : intentOf "add the route verb" = "add the route verb" := by decide

/-- **A real `pool/enqueue` item, shown**: the harness's clause is cut and the item's own words stay. -/
theorem intentOf_marker_witness :
    intentOf "add the route verb WORK DISCIPLINE: read every file this item names in ONE call"
      = "add the route verb" := by decide

/-- **Two markers, shown**: the cut is at the FIRST one, and the text between them (the item's own) stays whole. -/
theorem intentOf_twoMarkers_witness :
    intentOf "a  WORK DISCIPLINE: x  WORK DISCIPLINE: y" = "a " := by decide

/-! ## The item, and the state the questions are asked about -/

/-- **The state the questions are asked about**: the item's own words, under the key
`RouteQuestions.stateKey` (`"task"`), and no other member. -/
def stateOf (i : String) : Json := Json.mkObj [(RouteQuestions.stateKey, Json.str (intentOf i))]

/-- **The state is one member**: the intent under the questions' own state key — there is no second key for the
harness's instructions, the worker's brief or this specification to ride in on. -/
theorem stateOf_shape (i : String) :
    stateOf i = Json.mkObj [(RouteQuestions.stateKey, Json.str (intentOf i))] := rfl

/-- **The state carries the item's own words under the key the questions name**. -/
theorem stateOf_intent (i : String) :
    (stateOf i).getObjVal? RouteQuestions.stateKey = .ok (Json.str (intentOf i)) := rfl

/-- **The questions' state key is `task`**: the member above is the one `RouteQuestions` asks about. -/
theorem stateKey_eq : RouteQuestions.stateKey = "task" := rfl

/-! ## The two ladders' names, in both directions -/

/-- **A class's name**, as the item's field and the line spell it. -/
def className : Route.Class → String
  | .fast => "fast"
  | .everyday => "everyday"
  | .frontier => "frontier"

/-- **A level's name**, as the item's field, the profile's registry and the line spell it. -/
def levelName : Route.Level → String
  | .none => "none"
  | .low => "low"
  | .normal => "normal"
  | .high => "high"

/-- **The class a name stands for**: `none` for a name the ladder does not hold (the refusal is `explicitOf`'s). -/
def classOf (s : String) : Option Route.Class :=
  match s with
  | "fast" => some .fast
  | "everyday" => some .everyday
  | "frontier" => some .frontier
  | _ => none

/-- **The level a name stands for**: `none` for a name the ladder does not hold. -/
def levelOf (s : String) : Option Route.Level :=
  match s with
  | "none" => some .none
  | "low" => some .low
  | "normal" => some .normal
  | "high" => some .high
  | _ => none

/-- **A class's name is its own**: every class of the ladder reads back as itself. -/
theorem classOf_className (c : Route.Class) : classOf (className c) = some c := by cases c <;> rfl

/-- **A level's name is its own**: every level of the ladder reads back as itself. -/
theorem levelOf_levelName (l : Route.Level) : levelOf (levelName l) = some l := by cases l <;> rfl

/-- **The three classes' names, in the ladder's own order**: the list a caller writes, and the order the registries of
`registryOf` ask the profile in. -/
theorem className_all : (Route.Class.all.map className) = ["fast", "everyday", "frontier"] := rfl

/-- **The four levels' names, in the ladder's own order**, likewise. -/
theorem levelName_all : (Route.Level.all.map levelName) = ["none", "low", "normal", "high"] := rfl

/-- **A name `classOf` gives a class is one of the ladder's three**. -/
theorem classOf_some {s : String} {c : Route.Class} (h : classOf s = some c) :
    s ∈ ["fast", "everyday", "frontier"] := by
  unfold classOf at h
  split at h
  · simp
  · simp
  · simp
  · exact absurd h (by simp)

/-- **A name `levelOf` gives a level is one of the ladder's four**. -/
theorem levelOf_some {s : String} {l : Route.Level} (h : levelOf s = some l) :
    s ∈ ["none", "low", "normal", "high"] := by
  unfold levelOf at h
  split at h
  · simp
  · simp
  · simp
  · simp
  · exact absurd h (by simp)

/-! ## The two questions on the wire, and the answers read back -/

/-- **The questions of a routing request**: the two of `RouteQuestions.all`, each asked on the wire `LungSpec.JudgeWire`
carries — `reasoning` as a `score` over the level ladder's labels, `class` as a `choice` between the class ladder's
options — with the ladder's own names as the wire's keys. The order is the contract: a position of the question is the
rank of its option, and `Route.Answers` reads a probability list in that order. -/
def questions : List (String × JudgeWire.Question) :=
  [ (RouteQuestions.reasoning.key,
      .score RouteQuestions.reasoning.prompt (RouteQuestions.reasoning.options.map (fun o => o.value)))
  , (RouteQuestions.«class».key,
      .choice RouteQuestions.«class».prompt (RouteQuestions.«class».options.map (fun o => (o.value, o.text)))) ]

/-- **The request asks exactly two questions, named `reasoning` and `class`**: no third question rides along, and the
names are the two `LungSpec.RouteQuestions` keys (`keyOf_names` below says they are that table's, not words typed here). -/
theorem questions_keyOf_names :
    RouteQuestions.reasoning.key = "reasoning" ∧ RouteQuestions.«class».key = "class" := ⟨rfl, rfl⟩
theorem questions_names : (questions.map Prod.fst) = ["reasoning", "class"] := rfl

/-- **The `reasoning` question is a `score` over the ladder's four labels, in its order** (`none`, `low`, `normal`,
`high`): a reply's score probabilities are read as `Route.Level.all`'s ranks. -/
theorem questions_reasoning :
    (("reasoning", JudgeWire.Question.score RouteQuestions.reasoning.prompt ["none", "low", "normal", "high"])
      : String × JudgeWire.Question) ∈ questions ∧
      (RouteQuestions.reasoning.options.map (fun o => o.value)) = ["none", "low", "normal", "high"] :=
  ⟨List.mem_cons_self .., rfl⟩

/-- **The `class` question is a `choice` between the ladder's three classes, with the ladder's names as its wire keys**
(`fast`, `everyday`, `frontier`), so a reply's per-key probabilities are read as `Route.Class.all`'s ranks. -/
theorem questions_class :
    (("class", JudgeWire.Question.choice RouteQuestions.«class».prompt
        (RouteQuestions.«class».options.map (fun o => (o.value, o.text)))) : String × JudgeWire.Question) ∈ questions ∧
      (RouteQuestions.«class».options.map (fun o => o.value)) = ["fast", "everyday", "frontier"] :=
  ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩

/-- **The wire's keys are the ladders' own spellings**: every option the two questions offer is a value `classOf` /
`levelOf` reads back, so a name on the wire is a value of the ladder and never a word beside it. -/
theorem questions_keys_are_values :
    (∀ o ∈ RouteQuestions.«class».options, classOf o.value ≠ none) ∧
      (∀ o ∈ RouteQuestions.reasoning.options, levelOf o.value ≠ none) := by
  constructor
  · intro o ho
    simp only [RouteQuestions.«class», List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  · intro o ho
    simp only [RouteQuestions.reasoning, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

/-- **The reply's `reasoning` judgement**: the four `score` probabilities in the ladder's order, or `none` when the
reply does not decode, the answer is not a `score`, or it does not hold one probability per level — the failed judgement
`Route.Answers.levelP` needs. -/
def levelAnswer (reply : Json) : Option (List Nat) :=
  match JudgeWire.decode ⟨"", Json.mkObj [], questions⟩ reply with
  | .error _ => none
  | .ok as => match JudgeWire.lookupAnswer as RouteQuestions.reasoning.key with
    | some (.score ps) => if ps.length = Route.Level.all.length then some ps else none
    | _ => none

/-- **The reply's `class` judgement**: the three `choice` probabilities in the ladder's order (the wire's map keys are
the options' own names, so `readProbabilities` hands them back in the QUESTION's order), or `none` when the reply does
not decode, the answer is not a `choice`, or it does not hold one probability per class. -/
def classAnswer (reply : Json) : Option (List Nat) :=
  match JudgeWire.decode ⟨"", Json.mkObj [], questions⟩ reply with
  | .error _ => none
  | .ok as => match JudgeWire.lookupAnswer as RouteQuestions.«class».key with
    | some (.choice _ ps) => if (ps.map Prod.snd).length = Route.Class.all.length then some (ps.map Prod.snd) else none
    | _ => none

/-- **The judge's reply as `Route.Answers`**: `none` is a failed judgement (decision 0026), and a list that is not one
probability per option is a failed judgement too (`Route.Answers.classIndex`). -/
def answersOf (reply : Json) : Route.Answers :=
  { classP := classAnswer reply, levelP := levelAnswer reply }

/-- **A reply that does not decode is a failed judgement, both fields**: `answersOf` of any reply the wire refuses holds
`none` for the class and for the level — never a default read into the answer, never a truncated list. -/
theorem answersOf_none {reply : Json} {e : JudgeWire.DecodeError}
    (h : JudgeWire.decode ⟨"", Json.mkObj [], questions⟩ reply = .error e) :
    (answersOf reply).classP = none ∧ (answersOf reply).levelP = none := by
  unfold answersOf classAnswer levelAnswer
  rw [h]
  exact ⟨rfl, rfl⟩

/-- **A field's source, as the line spells it**: `item`, `router` or `default` (`Route.Source`). -/
def sourceName : Route.Source → String
  | .item => "item"
  | .router => "router"
  | .default => "default"

/-- **The three names, shown**: the three values `Route.Source` can hold are written as `item`, `router` and `default`,
and `json_shape` shows those are the only strings the line's two source members take. -/
theorem sourceName_witness :
    sourceName .item = "item" ∧ sourceName .router = "router" ∧ sourceName .default = "default" :=
  ⟨rfl, rfl, rfl⟩

/-- **The line's fields, as the JSON spells them**: the decided class and its source, the decided level and its source,
and the route the host's registry serves for that pair — its model and its provider reasoning parameter. -/
def json (d : Route.Decision) (r : Route.Route) : Json :=
  Json.mkObj
    [ ("class", Json.str (className d.class))
    , ("level", Json.str (levelName d.level))
    , ("model", Json.str r.model)
    , ("reasoning", r.reasoning.map Json.str |>.getD Json.null)
    , ("classSource", Json.str (sourceName d.classSource))
    , ("levelSource", Json.str (sourceName d.levelSource)) ]

/-- **The object's shape is exactly six members**: the class and its source, the level and its source, the model and the
parameter — no sentence, no status, no error field. -/
theorem json_shape (d : Route.Decision) (r : Route.Route) :
    json d r = Json.mkObj
      [ ("class", Json.str (className d.class))
      , ("level", Json.str (levelName d.level))
      , ("model", Json.str r.model)
      , ("reasoning", r.reasoning.map Json.str |>.getD Json.null)
      , ("classSource", Json.str (sourceName d.classSource))
      , ("levelSource", Json.str (sourceName d.levelSource)) ] := rfl

/-- **The one line of `lung-agent route`**: `json` compressed — what the command prints, ONE line, whose six members
are `json_shape`'s (no sentence, no status, no error field). -/
def line (d : Route.Decision) (r : Route.Route) : String := (json d r).compress

/-- **The line names the decided class**, under `class`, beside its source. -/
theorem line_class (d : Route.Decision) (r : Route.Route) :
    (json d r).getObjVal? "class" = .ok (Json.str (className d.class)) :=
  by simp +decide [json, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.get?,
    SMap.insertEntry, SMap.lookup, SMap.empty, pure, Except.pure]

/-- **The line names the decided level**, under `level`, beside its source. -/
theorem line_level (d : Route.Decision) (r : Route.Route) :
    (json d r).getObjVal? "level" = .ok (Json.str (levelName d.level)) :=
  by simp +decide [json, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.get?,
    SMap.insertEntry, SMap.lookup, SMap.empty, pure, Except.pure]

/-- **The line names the route's model**, under `model`. -/
theorem line_model (d : Route.Decision) (r : Route.Route) :
    (json d r).getObjVal? "model" = .ok (Json.str r.model) :=
  by simp +decide [json, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.get?,
    SMap.insertEntry, SMap.lookup, SMap.empty, pure, Except.pure]

/-- **The line names the provider's reasoning parameter, or JSON `null` when the registry sets none** — an absent
parameter is written as absent, never as an empty string a provider would be sent. -/
theorem line_reasoning (d : Route.Decision) (r : Route.Route) :
    (json d r).getObjVal? "reasoning" = .ok (r.reasoning.map Json.str |>.getD Json.null) :=
  by simp +decide [json, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.get?,
    SMap.insertEntry, SMap.lookup, SMap.empty, pure, Except.pure]

/-- **The line says where each field came from**: `item`, `router` or `default`, so a run the configured default routed
can be told from one the judgement routed. -/
theorem line_sources (d : Route.Decision) (r : Route.Route) :
    (json d r).getObjVal? "classSource" = .ok (Json.str (sourceName d.classSource)) ∧
      (json d r).getObjVal? "levelSource" = .ok (Json.str (sourceName d.levelSource)) :=
  by simp +decide [json, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.get?,
    SMap.insertEntry, SMap.lookup, SMap.empty, pure, Except.pure]

/-- **A line, shown**: the six members of an item the router put on the `everyday` route at `normal`, in the JSON's own
sorted order — the shape a caller of `lung-agent route` reads. -/
theorem line_witness :
    json ⟨.everyday, .normal, .router, .router⟩ ⟨"m1", some "normal"⟩
      = Json.mkObj
        [ ("class", Json.str "everyday"), ("level", Json.str "normal"), ("model", Json.str "m1")
        , ("reasoning", Json.str "normal"), ("classSource", Json.str "router")
        , ("levelSource", Json.str "router") ] := rfl

/-! ## The item as the queue carries it, and the host's own registry -/

/-- **A string field of an object**: `none` when it is absent or is not a string. -/
def strField (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- **An object field of an object**: `none` when it is absent or is not an object. -/
def objField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok o@(.obj _) => some o
  | _ => none

/-- **The item's own words, from the item's JSON** — `stateOf` of the item's `intent`. An item with no `intent` string
is not a task and there is nothing to ask about: `error`, never an empty state the judge would be asked about. -/
def stateOfItem (item : Json) : Except String Json :=
  match strField item "intent" with
  | some i => .ok (stateOf i)
  | none => .error "the item has no intent: there is nothing to ask the decision model about"

/-- **The state of an item is the state of its intent**: the item's own words, under the questions' state key. -/
theorem stateOfItem_ok (item : Json) (i : String) (h : strField item "intent" = some i) :
    stateOfItem item = .ok (stateOf i) := by
  unfold stateOfItem
  rw [h]

/-- **An item with no intent is refused**: no state is invented for it. -/
theorem stateOfItem_none (item : Json) (h : strField item "intent" = none) :
    ∃ e, stateOfItem item = .error e := by
  refine ⟨"the item has no intent: there is nothing to ask the decision model about", ?_⟩
  unfold stateOfItem
  rw [h]

/-- **The item's `route_class`, as a value of the ladder**: `none` when the item names none, a REFUSAL when it names
something the ladder does not hold — a name that is not a value is not a value, and is never read as absent. The item's
`class` key is NOT this one: in the pool it holds the WORK class of a backlog item (`docs`, `impl`, `spec`, `scout`, set
by `pool/enqueue` from the backlog's kind), a different vocabulary, so the router's two fields are named apart from it. -/
def classField (item : Json) : Except String (Option Route.Class) :=
  match strField item "route_class" with
  | none => .ok none
  | some s => match classOf s with
    | some c => .ok (some c)
    | none => .error s!"the item's route_class '{s}' is not a class (fast, everyday, frontier)"

/-- **The item's `route_reasoning`, as a value of the ladder**, by the same rule (and named apart from the item's work
class for the same reason). -/
def levelField (item : Json) : Except String (Option Route.Level) :=
  match strField item "route_reasoning" with
  | none => .ok none
  | some s => match levelOf s with
    | some l => .ok (some l)
    | none => .error s!"the item's route_reasoning '{s}' is not a level (none, low, normal, high)"

/-- **The item's explicit fields**, each read on its own: a refusal in either is the whole item's refusal (nothing is
routed from an item half of whose fields could not be read). -/
def explicitOf (item : Json) : Except String Route.Explicit :=
  match classField item, levelField item with
  | .ok c, .ok l => .ok ⟨c, l⟩
  | .error e, _ => .error e
  | _, .error e => .error e

/-- **An item's explicit class is read as itself** (and `Route.decide_explicit_class` then makes it the decision's, with
source `item`). -/
theorem explicitOf_class {item : Json} {c : Route.Class} {e : Route.Explicit}
    (hc : classField item = .ok (some c)) (h : explicitOf item = .ok e) : e.class = some c := by
  unfold explicitOf at h
  cases hl : levelField item with
  | error why => rw [hc, hl] at h; exact absurd h (by simp)
  | ok l => rw [hc, hl] at h; cases h; rfl

/-- **An item's explicit level is read as itself** (and `Route.decide_explicit_level` then makes it the decision's). -/
theorem explicitOf_level {item : Json} {l : Route.Level} {e : Route.Explicit}
    (hl : levelField item = .ok (some l)) (h : explicitOf item = .ok e) : e.level = some l := by
  unfold explicitOf at h
  cases hc : classField item with
  | error why => rw [hc, hl] at h; exact absurd h (by simp)
  | ok c => rw [hc, hl] at h; cases h; rfl

/-- **An item that names nothing has no explicit field**: both fields absent, and the router decides both. -/
theorem explicitOf_none {item : Json} {e : Route.Explicit}
    (hc : classField item = .ok none) (hl : levelField item = .ok none) (h : explicitOf item = .ok e) :
    e.class = none ∧ e.level = none := by
  unfold explicitOf at h
  rw [hc, hl] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- **A `route_class` the ladder does not hold is refused**, never silently absent: an item whose `route_class` is
`fastt` is an error, not a field the router decides. -/
theorem classField_bad {item : Json} {s : String} (hs : strField item "route_class" = some s)
    (hc : classOf s = none) :
    classField item = .error s!"the item's route_class '{s}' is not a class (fast, everyday, frontier)" := by
  unfold classField
  rw [hs]
  dsimp only
  rw [hc]

/-- **A `route_reasoning` the ladder does not hold is refused**, likewise. -/
theorem levelField_bad {item : Json} {s : String} (hs : strField item "route_reasoning" = some s)
    (hl : levelOf s = none) :
    levelField item = .error s!"the item's route_reasoning '{s}' is not a level (none, low, normal, high)" := by
  unfold levelField
  rw [hs]
  dsimp only
  rw [hl]

/-- **A route the host's `classes` object spells for one pair**: the class's `model`, and the provider's reasoning
parameter the class's `levels` object gives for the level. `none` when the object has no such class, no such level for
it, or no `model` — a registry entry is a model AND a parameter or it is not an entry, and the host's profile is the only
place either is spelled. -/
def routeAt (classes : Json) (c l : String) : Option Route.Route :=
  match objField classes c with
  | none => none
  | some co =>
    match strField co "model", (objField co "levels").bind (fun ls => strField ls l) with
    | some m, some v => some ⟨m, some v⟩
    | _, _ => none

/-- **The host's registry, from its profile's `classes` object**: one entry per (class, level) the object spells, asked
of the two ladders and nothing else. The profile is DATA (decision 0030 section 4): this spec names no model and no
parameter, and a pair the object does not spell is not an entry (which is what makes `Route.resolve` walk up). -/
def registryOf (classes : Json) : Route.Registry :=
  Route.Class.all.flatMap fun c =>
    Route.Level.all.filterMap fun l =>
      (routeAt classes (className c) (levelName l)).map fun r => (c, l, r)

/-- **An entry of the registry is a pair the profile spells**: `registryOf` invents nothing — every entry comes from the
profile's own `classes` object, at the class's own name and the level's own name. -/
theorem mem_registryOf {classes : Json} {c : Route.Class} {l : Route.Level} {r : Route.Route} :
    (c, l, r) ∈ registryOf classes ↔ routeAt classes (className c) (levelName l) = some r := by
  unfold registryOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c', _, hc'⟩
    rw [List.mem_filterMap] at hc'
    obtain ⟨l', _, hl'⟩ := hc'
    rw [Option.map_eq_some_iff] at hl'
    obtain ⟨r', hr, he⟩ := hl'
    obtain ⟨rfl, rfl⟩ := he
    exact hr
  · intro h
    refine ⟨c, Route.Class.mem_all c, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨l, Route.Level.mem_all l, by rw [h]; rfl⟩

/-- **The registry answers only what the profile spells**: `Route.lookup`'s route for a pair is the profile's own entry
at that pair (`Route.lookup_sound` read through `mem_registryOf`). -/
theorem lookup_registryOf {classes : Json} {c : Route.Class} {l : Route.Level} {r : Route.Route}
    (h : (registryOf classes).lookup c l = some r) :
    routeAt classes (className c) (levelName l) = some r :=
  (mem_registryOf).mp (Route.lookup_sound (registryOf classes) c l r h)

/-- **A profile with one class, shown**: a `classes` object spelling `everyday` with a model and a parameter per level gives
that class's `normal` pair its own model and parameter, gives NO entry for a class the profile does not spell
(`fast`), and `Route.resolve` walks UP over exactly that gap to the nearest class it does spell. -/
theorem registryOf_witness :
    let classes := Json.mkObj
      [("everyday", Json.mkObj
        [("model", Json.str "m-everyday"),
         ("levels", Json.mkObj
           [("none", Json.str "none"), ("low", Json.str "low"),
            ("normal", Json.str "low"), ("high", Json.str "high")])])]
    (registryOf classes).lookup .everyday .normal = some ⟨"m-everyday", some "low"⟩ ∧
      (registryOf classes).lookup .fast .normal = none ∧
      (registryOf classes).resolve .fast .normal = some (.everyday, ⟨"m-everyday", some "low"⟩) := by
  decide

/-- **The host's configuration, as its profile spells it**: the registry (its `classes` object) and the two fallbacks a
failed judgement takes (`route_default_class`, `route_default_level`). `none` when the profile spells no registry or
either fallback: a host that cannot say what a failed judgement falls back ON has no router, and the command refuses
instead of guessing one. -/
structure HostConfig where
  /-- The pairs the profile's `classes` object spells. -/
  registry : Route.Registry
  /-- The class a failed judgement falls back on. -/
  «class» : Route.Class
  /-- The level a failed judgement falls back on. -/
  level : Route.Level
  deriving Repr, DecidableEq

/-- **The fallbacks a `Config` reads**: the host's two defaults, which is what `Route.decide` takes. -/
def HostConfig.config (h : HostConfig) : Route.Config := ⟨h.class, h.level⟩

/-- **The host's configuration from its profile**: `classes`, `route_default_class` and `route_default_level`, each read
as a value of its ladder. Anything unreadable is `none`, and nothing is invented in its place. -/
def hostOf (prof : Json) : Option HostConfig :=
  match objField prof "classes", strField prof "route_default_class", strField prof "route_default_level" with
  | some cs, some c, some l =>
    match classOf c, levelOf l with
    | some cc, some ll => some ⟨registryOf cs, cc, ll⟩
    | _, _ => none
  | _, _, _ => none

/-- **A host that spells no registry has no router**: `hostOf` invents no `classes` object. -/
theorem hostOf_no_classes (prof : Json) (h : objField prof "classes" = none) : hostOf prof = none := by
  unfold hostOf
  rw [h]

/-- **A host whose fallback class is not a class has no router**: `fastt` is refused, never read as `fast`. -/
theorem hostOf_bad_class (prof : Json) (cs : Json) (s l : String)
    (hc : objField prof "classes" = some cs) (hs : strField prof "route_default_class" = some s)
    (hl : strField prof "route_default_level" = some l) (hbad : classOf s = none) : hostOf prof = none := by
  unfold hostOf
  rw [hc, hs, hl]
  dsimp only
  rw [hbad]

/-- **A host whose fallback LEVEL is not a level has no router** either: `lots` is refused, never read as a level (its
`route_default_class` is perfectly good here, so this is the level's own refusal). -/
theorem hostOf_bad_level (prof : Json) (cs : Json) (s l : String)
    (hc : objField prof "classes" = some cs) (hs : strField prof "route_default_class" = some s)
    (hl : strField prof "route_default_level" = some l) (hgood : classOf s ≠ none) (hbad : levelOf l = none) :
    hostOf prof = none := by
  unfold hostOf
  rw [hc, hs, hl]
  dsimp only
  cases hc' : classOf s with
  | none => exact absurd hc' hgood
  | some cc => rw [hbad]

/-! ## The truth table of the whole command: `route` -/

/-- **What the router answered**: a route (`class`: the class the registry served, `decision`: the class, the level and
the two sources, `route`: the model and the parameter), or a REFUSAL with its reason — the item's field is not a value,
or the host's registry serves no class at or above the decided one for that level. -/
inductive Verdict where
  /-- The routing: the class that serves the pair, the decision and its route. -/
  | routed («class» : Route.Class) (decision : Route.Decision) (route : Route.Route)
  /-- No route: what is wrong, in one sentence, for the operator (`pool/claim` then keeps its configured default). -/
  | refused (why : String)
  deriving Repr, DecidableEq

/-- **THE ROUTE**: the item's explicit fields, the judge's answers and the host's profile in; the class, the level, the
two sources and the route out — or a refusal. `Route.decide` decides the class and the level (explicit wins, a failed
judgement is the configured default) and `Route.plan` resolves the pair through the host's own registry, upward. -/
def route (host : HostConfig) (e : Route.Explicit) (a : Route.Answers) : Verdict :=
  match Route.plan host.registry (Route.decide host.config e a) with
  | some (c, r) => .routed c (Route.decide host.config e a) r
  | none => .refused
      s!"the host's classes object serves no {levelName (Route.decide host.config e a).level} at or above \
        {className (Route.decide host.config e a).class}"

/-- **An item's explicit class is the class the route names**, whatever the judge answered, and its source is `item`:
the truth table's `Route.decide_explicit_class` carried through `route`. -/
theorem route_item_class {host : HostConfig} {e : Route.Explicit} {a : Route.Answers} {c c' : Route.Class}
    {d : Route.Decision} {r : Route.Route} (hc : e.class = some c) (h : route host e a = .routed c' d r) :
    d.class = c ∧ d.classSource = .item := by
  unfold route at h
  split at h
  · next c0 r0 heq =>
    cases h
    exact Route.decide_explicit_class host.config e a c hc
  · exact absurd h (by simp)

/-- **An item's explicit level is the level the route names**, with source `item`. -/
theorem route_item_level {host : HostConfig} {e : Route.Explicit} {a : Route.Answers} {l : Route.Level}
    {c' : Route.Class} {d : Route.Decision} {r : Route.Route} (hl : e.level = some l)
    (h : route host e a = .routed c' d r) : d.level = l ∧ d.levelSource = .item := by
  unfold route at h
  split at h
  · next c0 r0 heq => cases h; exact Route.decide_explicit_level host.config e a l hl
  · exact absurd h (by simp)

/-- **A failed judgement is the host's configured default**, tagged `default` (and never `router`): decision 0026's
fail-closed rule, carried through `route`. -/
theorem route_default_on_failure {host : HostConfig} {e : Route.Explicit} {a : Route.Answers}
    {c' : Route.Class} {d : Route.Decision} {r : Route.Route} (hc : e.class = none) (ha : a.classP = none)
    (h : route host e a = .routed c' d r) : d.class = host.class ∧ d.classSource = .default := by
  unfold route at h
  split at h
  · next c0 r0 heq => cases h; exact Route.decide_class_failed host.config e a hc ha
  · exact absurd h (by simp)

/-- **A failed level judgement is the host's configured default too**, tagged `default`. -/
theorem route_level_default_on_failure {host : HostConfig} {e : Route.Explicit} {a : Route.Answers}
    {c' : Route.Class} {d : Route.Decision} {r : Route.Route} (hl : e.level = none) (ha : a.levelP = none)
    (h : route host e a = .routed c' d r) : d.level = host.level ∧ d.levelSource = .default := by
  unfold route at h
  split at h
  · next c0 r0 heq => cases h; exact Route.decide_level_failed host.config e a hl ha
  · exact absurd h (by simp)

/-- **The route is a pair the host's registry spells**, at a class at or above the decided one and the SMALLEST such
(`Route.resolve_configured`, `Route.resolve_atOrAbove`, `Route.resolve_smallest`): what the line says is served by the
profile, never by a table in the spec, and no nearer class of the profile was skipped. -/
theorem route_configured {host : HostConfig} {e : Route.Explicit} {a : Route.Answers} {c' : Route.Class}
    {d : Route.Decision} {r : Route.Route} (h : route host e a = .routed c' d r) :
    (c', d.level, r) ∈ host.registry ∧ d.class ≤ c' ∧
      ∀ c'', d.class ≤ c'' → c'' < c' → host.registry.lookup c'' d.level = none := by
  have he : Route.plan host.registry (Route.decide host.config e a) = some (c', r) := by
    unfold route at h
    split at h
    · next c0 r0 h0 =>
      cases h
      exact h0
    · exact absurd h (by simp)
  have hd : d = Route.decide host.config e a := by
    unfold route at h
    split at h
    · next c0 r0 _ => cases h; rfl
    · exact absurd h (by simp)
  rw [hd]
  exact ⟨Route.resolve_configured host.registry (Route.decide host.config e a).class
      (Route.decide host.config e a).level c' r (by simpa [Route.plan] using he),
    Route.resolve_atOrAbove host.registry (Route.decide host.config e a).class
      (Route.decide host.config e a).level c' r (by simpa [Route.plan] using he),
    Route.resolve_smallest host.registry (Route.decide host.config e a).class
      (Route.decide host.config e a).level c' r (by simpa [Route.plan] using he)⟩

/-- **A refusal IS a plan of `none`**: nothing is routed, so there is no line to print — the caller (the claim) then
runs the host's configured route. -/
theorem route_refused {host : HostConfig} {e : Route.Explicit} {a : Route.Answers} {why : String}
    (h : route host e a = .refused why) : Route.plan host.registry (Route.decide host.config e a) = none := by
  unfold route at h
  split at h
  · exact absurd h (by simp)
  · assumption


/-! ### Non-vacuity: every hypothesis above can be met

Each `…_witness` beside a conditional theorem pairs that theorem's hypothesis with it applied at concrete values, so no
statement here is about an item, a profile or an answer that cannot exist. -/

/-- **A concrete item**: three fields of a `pool/enqueue` body, the harness's clause included in its intent. -/
def wItem : Json := Json.mkObj
  [("id", Json.str "r1"),
   ("intent", Json.str "delete the unused import WORK DISCIPLINE: read every file"),
   ("route_class", Json.str "fast"), ("route_reasoning", Json.str "high")]

/-- **A concrete host profile**: one class with a model and a parameter per level, and the two fallbacks. -/
def wProfile : Json := Json.mkObj
  [("id", Json.str "h1"), ("model", Json.str "m-configured"),
   ("route_default_class", Json.str "everyday"), ("route_default_level", Json.str "normal"),
   ("classes", Json.mkObj
     [("everyday", Json.mkObj
       [("model", Json.str "m-everyday"),
        ("levels", Json.mkObj
          [("none", Json.str "none"), ("low", Json.str "low"),
           ("normal", Json.str "low"), ("high", Json.str "high")])])])]

/-- **The classes object of `wProfile`**: the profile's own, read back (a total read: an absent object is the empty one,
which has no entry — the `none` of `hostOf`). -/
def wClasses : Json := (objField wProfile "classes").getD (Json.mkObj [])

/-- **The host of `wProfile`**, for the truth-table witnesses. -/
def wHost : HostConfig := ⟨registryOf wClasses, .everyday, .normal⟩

/-- **A well-formed answer pair**: the class `fast` (index 0 highest) and the level `high` (index 3). -/
def wAnswersR : Route.Answers := ⟨some [900, 60, 40], some [10, 20, 30, 940]⟩

/-- **`stateOfItem_ok`'s hypothesis is met**: an item with an intent gives the state of that intent, and an item without one
is refused (`stateOfItem_none`'s) — no state is invented for it. -/
theorem stateOfItem_witness :
    stateOfItem wItem = .ok (stateOf "delete the unused import WORK DISCIPLINE: read every file") ∧
      stateOfItem (Json.mkObj []) = .error "the item has no intent: there is nothing to ask the decision model about" :=
  ⟨stateOfItem_ok wItem _ rfl, rfl⟩

/-- **The explicit-field theorems' hypotheses are met**: `wItem`'s `route_class` is `fast` and its `route_reasoning` is
`high`, both read as themselves; an item that names neither has neither; and an item naming a name outside a ladder is
refused (`classField_bad`'s conclusion) instead of being read as absent. -/
theorem explicitOf_witness :
    (classField wItem = .ok (some .fast)) ∧ (levelField wItem = .ok (some .high)) ∧
      (explicitOf wItem = .ok ⟨some .fast, some .high⟩) ∧
      (explicitOf (Json.mkObj [("id", Json.str "r2")]) = .ok ⟨none, none⟩) ∧
      (classField (Json.mkObj [("route_class", Json.str "fastt")])
        = .error "the item's route_class 'fastt' is not a class (fast, everyday, frontier)") ∧
      (levelField (Json.mkObj [("route_reasoning", Json.str "lots")])
        = .error "the item's route_reasoning 'lots' is not a level (none, low, normal, high)") := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact classField_bad (item := Json.mkObj [("route_class", Json.str "fastt")]) rfl (by decide)
  · exact levelField_bad (item := Json.mkObj [("route_reasoning", Json.str "lots")]) rfl (by decide)

/-- **`hostOf`'s positive hypothesis is met**: `wProfile` is a host with a registry of the four `everyday` pairs and the
two configured fallbacks, recorded as they are spelled. -/
theorem hostOf_witness :
    hostOf wProfile = some ⟨registryOf wClasses, .everyday, .normal⟩ := rfl

/-- **`hostOf_bad_class` and `hostOf_bad_level`'s hypotheses are met**: a profile whose `route_default_class` is `fastt` has
no router (never the class `fast`), and one whose `route_default_class` is good but whose `route_default_level` is `lots`
has none either (never a level read out of a word). -/
theorem hostOf_bad_class_witness :
    hostOf (Json.mkObj
      [("classes", Json.mkObj [("everyday", Json.mkObj [("model", Json.str "m")])]),
       ("route_default_class", Json.str "fastt"), ("route_default_level", Json.str "normal")]) = none ∧
      hostOf (Json.mkObj
      [("classes", Json.mkObj [("everyday", Json.mkObj [("model", Json.str "m")])]),
       ("route_default_class", Json.str "everyday"), ("route_default_level", Json.str "lots")]) = none :=
  ⟨hostOf_bad_class _ _ "fastt" "normal" rfl rfl rfl (by decide),
   hostOf_bad_level _ _ "everyday" "lots" rfl rfl rfl (by decide) (by decide)⟩

/-- **`route_item_class` and `route_item_level`'s hypotheses are met**: an item naming both fields gets them both, with
source `item`, whatever the judge answered — the registry serves `(fast, high)` upward at `everyday`'s `high` entry. -/
theorem route_item_witness :
    (route wHost ⟨some .fast, some .high⟩ wAnswersR) =
      .routed .everyday ⟨.fast, .high, .item, .item⟩ ⟨"m-everyday", some "high"⟩ := by decide

/-- **`route_default_on_failure`'s hypothesis is met**: no explicit field and two failed judgements give the host's
`everyday`/`normal`, both tagged `default`, on the `(everyday, normal)` entry the profile spells (its `low`). -/
theorem route_default_witness :
    (route wHost ⟨none, none⟩ ⟨none, none⟩) =
      .routed .everyday ⟨.everyday, .normal, .default, .default⟩ ⟨"m-everyday", some "low"⟩ := by decide

/-- **`route_refused`'s hypothesis is met**: the judge chooses `frontier` with `high`, and this host spells `everyday`
only — which is BELOW frontier, so `Route.resolve` (which walks up, never down) finds nothing and the answer is a
refusal that names no route. -/
theorem route_refused_witness :
    route wHost ⟨none, none⟩ ⟨some [10, 20, 70], some [10, 20, 30, 940]⟩ =
      .refused "the host's classes object serves no high at or above frontier" := by decide

/-- **`not_occurs_nil`'s hypothesis is met**: `marker.toList` is non-empty, and `[]` holds no occurrence of it. -/
theorem witness_not_occurs_nil : marker.toList ≠ [] ∧ ¬ Occurs marker.toList [] :=
  ⟨marker_ne_nil, not_occurs_nil marker_ne_nil⟩

/-- **`startsWith_pre` and `startsWith_mono`'s hypotheses are met**: `"ab".toList` begins `"abc".toList`, which is a prefix of `"abcd".toList`, so `"ab".toList` begins `"abcd".toList`. -/
theorem witness_startsWith_pre_mono :
    startsWith "ab".toList "abc".toList = true ∧
      Pre "ab".toList "abc".toList ∧
      Pre "abc".toList "abcd".toList ∧
      startsWith "ab".toList "abcd".toList = true := by
  have hpre : Pre "abc".toList "abcd".toList := ⟨['d'], by decide⟩
  exact ⟨by decide, startsWith_pre (by decide), hpre, startsWith_mono (x := "abc".toList) hpre (by decide)⟩

/-- **`before_head`, `before_noOccurs`, and `before_none_eq`'s hypotheses are met**: a string starting with `marker` cuts to `[]`, cutting removes any occurrence of `marker`, and a string with no `marker` is unchanged. -/
theorem witness_before_cut :
    startsWith marker.toList (marker ++ " x").toList = true ∧
      before marker.toList (marker ++ " x").toList = [] ∧
      ¬ Occurs marker.toList (before marker.toList ("hi" ++ marker ++ " x").toList) ∧
      ¬ Occurs marker.toList "plain".toList ∧
      before marker.toList "plain".toList = "plain".toList := by
  refine ⟨by decide, before_head (by decide), before_noOccurs marker_ne_nil _, ?_, ?_⟩
  · intro h
    rcases h with ⟨p, q, hpq⟩
    have hl : ("plain".toList : List Char).length = (p ++ marker.toList ++ q).length := by rw [hpq]
    have hm : marker.toList.length = 17 := by decide
    have hp' : "plain".toList.length = 5 := by decide
    simp only [List.length_append] at hl
    omega
  · exact before_none_eq "plain".toList (fun h => by
      rcases h with ⟨p, q, hpq⟩
      have hl : ("plain".toList : List Char).length = (p ++ marker.toList ++ q).length := by rw [hpq]
      have hm : marker.toList.length = 17 := by decide
      have hp' : "plain".toList.length = 5 := by decide
      simp only [List.length_append] at hl
      omega)

/-- **`intentOf_plain` and `intentOf_head`'s hypotheses are met**: a plain intent has no marker and stays whole; an intent opening with `marker` becomes `""`. -/
theorem witness_intentOf_hyp :
    ¬ Occurs marker.toList "plain".toList ∧ intentOf "plain" = "plain" ∧
      startsWith marker.toList (marker ++ " x").toList = true ∧ intentOf (marker ++ " x") = "" := by
  refine ⟨witness_before_cut.2.2.2.1, intentOf_plain "plain" witness_before_cut.2.2.2.1,
    by decide, intentOf_head (marker ++ " x") (by decide)⟩

/-- **`classOf_some` and `levelOf_some`'s hypotheses are met**: `"fast"` decodes to `some .fast` and `"high"` decodes to `some .high`. -/
theorem witness_classOf_levelOf_some :
    classOf "fast" = some .fast ∧ "fast" ∈ ["fast", "everyday", "frontier"] ∧
      levelOf "high" = some .high ∧ "high" ∈ ["none", "low", "normal", "high"] := by
  decide

/-- **`answersOf_none`'s hypothesis is met**: `Json.null` fails `JudgeWire.decode` with `.notObject`, so `answersOf Json.null` has `none` for both fields. -/
theorem witness_answersOf_none :
    JudgeWire.decode ⟨"", Json.mkObj [], questions⟩ Json.null = .error .notObject ∧
      (answersOf Json.null).classP = none ∧ (answersOf Json.null).levelP = none := by
  have h : JudgeWire.decode ⟨"", Json.mkObj [], questions⟩ Json.null = .error .notObject := rfl
  exact ⟨h, (answersOf_none h).1, (answersOf_none h).2⟩

/-- **`hostOf_no_classes`'s hypothesis is met**: an empty profile has no `classes` object, so `hostOf` is `none`. -/
theorem witness_hostOf_no_classes :
    objField (Json.mkObj []) "classes" = none ∧ hostOf (Json.mkObj []) = none :=
  ⟨rfl, hostOf_no_classes (Json.mkObj []) rfl⟩

/-- **`route_configured`'s hypothesis is met**: `route wHost ⟨some .fast, some .high⟩ wAnswersR` routes to `.everyday`, which is in `wHost.registry`, at or above `.fast`, and minimal. -/
theorem witness_route_configured :
    route wHost ⟨some .fast, some .high⟩ wAnswersR =
      .routed .everyday ⟨.fast, .high, .item, .item⟩ ⟨"m-everyday", some "high"⟩ ∧
      (.everyday, .high, ⟨"m-everyday", some "high"⟩) ∈ wHost.registry ∧
      Route.Class.fast ≤ Route.Class.everyday ∧
      ∀ c'', Route.Class.fast ≤ c'' → c'' < Route.Class.everyday → wHost.registry.lookup c'' .high = none := by
  have hc := route_configured route_item_witness
  exact ⟨route_item_witness, hc.1, hc.2.1, hc.2.2⟩

end RouteRun
end LungSpec
