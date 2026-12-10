import LeanJson.Compat
import LungSpec.SortCore
/-! # ScoreboardFormat: the wire contract of the scoreboard library (decision 0058, order of work item 2)

UNWIRED: nothing in `impl/` imports this module, and it imports only `LeanJson.Compat` and `LungSpec.SortCore` (the baseline order is `SortCore.sortBy`, core's merge sort). The types `Reading`, `Floor` and `Entry` below are the MINIMAL LOCAL structures of the core (`LungSpec.Scoreboard` had not landed when this was written), with the field names the decision gives (`metric`, `value`, `unit`; `metric`, `direction`, `floor`; the history entry's `at` is written `at_` because `at` is a Lean keyword): when the core lands they are replaced by its types, a rename and nothing more. No project, language or metric is named here: these formats are GENERIC.

Three text formats, each one JSON object per line, each carrying `"v": 1` (the protocol version: a decoder refuses a version it does not know, typed, `Why.unknownVersion`):

* the PROVIDER PROTOCOL `{"v":1,"metric":M,"value":N,"unit":U}` (`unit` optional text for people, `value` a natural number): `decodeReadings`, `encodeReading`, `encodeReadings`;
* the BASELINE FILE `{"v":1,"metric":M,"direction":"higher"|"lower","floor":N}`: `decodeBaseline`, `encodeBaseline` (in the order of the metric's name, `sortFloors`);
* the HISTORY FILE `{"v":1,"at":N,"metric":M,"event":"banked"|"added"|"reset","before":N|null,"after":N|null,"reason":S|null,"author":S|null}`: `decodeHistory`, `encodeHistory`, in the order given (a series).

A blank line is skipped. A line that does not decode is a typed `Refusal`: the 1-based line number and WHAT is wrong (`Why`: not JSON, not an object, a missing key, a wrong type, an unknown version, an unknown word, a duplicate metric). The text is cut into lines by a structural function (`splitLines`), and a line is read by `Json.parse` (a format WE define), reached through the decoders' parameter `p` so that the theorems are over any parser (and `decodeReadings` and the others are the instance `Json.parse`).

**What is proved and what is trusted.** `Json.parse` and `Json.compress` are opaque to the kernel, so the text round trips cannot be proved of them. They are proved of ANY parser and renderer that are faithful on the objects the encoder writes (`LineOK`: the parser reads back what the renderer wrote, the written line has no newline and is not blank); the faithfulness of the real pair is the one trusted fact (a boundary), checked below by `#guard` on the real pair for concrete values. Everything else (the objects, the keys, the refusals, the line numbers, the order) is proved. The round trips at the object level (`readingOfJson_readingJson`, `floorOfJson_floorJson`, `entryOfJson_entryJson`) need no hypothesis.

**The migration** `fromLegacy` reads today's `scripts/scoreboard-baseline.txt` (`name share deciding`, whitespace-separated, `#` comments, blank lines skipped) into the floors `NAME.specified` (higher) and `NAME.deciding` (lower), in file order, refusing a duplicate name. `fromLegacy_example` pins it with the file's actual text.

Theorems (each has a witness, an `example` whose hypothesis holds):

* `decode_encode_readings`, `decode_encode_baseline`, `decode_encode_history`: the round trips, for every value the encoder produces (readings and floors with distinct metrics; the baseline comes back SORTED).
* `decodeReadings_refuses_duplicate` (a repeated metric is refused, naming the line of the second), `dupCheck_refuses_any` (any list with a repeated key is refused).
* `decodeReadings_refuses_unknown_version` (a line whose `v` is not 1 is refused with that number).
* `decodeReadings_names_line` (a bad line after good ones is refused with its own 1-based number; witness: a bad third line).
* `encodeBaseline_sorted` (the encoding is in metric order, so the file is diff-friendly), `sortFloors_perm` (and loses no floor).
* `fromLegacy_example`.

Not proved: that `Json.parse` reads back `Json.compress` (see above), and nothing is said about `String` functions for general strings. -/
namespace LungSpec.ScoreboardFormat
open LeanJson.Compat

/-! ## Types -/

inductive Direction where
  | higher
  | lower
  deriving DecidableEq, Repr

inductive Event where
  | banked
  | added
  | reset
  deriving DecidableEq, Repr

/-- A provider's reading of one metric. `unit` is text for people. -/
structure Reading where
  metric : String
  value : Nat
  unit : Option String := none
  deriving DecidableEq, Repr

/-- One floor of the baseline. -/
structure Floor where
  metric : String
  direction : Direction
  floor : Nat
  deriving DecidableEq, Repr

/-- One line of the history: what happened to a metric's floor. -/
structure Entry where
  at_ : Nat
  metric : String
  event : Event
  before : Option Nat
  after : Option Nat
  reason : Option String
  author : Option String
  deriving DecidableEq, Repr

abbrev Baseline := List Floor

/-- WHAT is wrong with a line. -/
inductive Why where
  | notJson (message : String)
  | notObject
  | missingKey (key : String)
  | wrongType (key : String)
  | unknownVersion (v : Nat)
  | unknownWord (key : String) (word : String)
  | duplicate (metric : String)
  | legacyFields (count : Nat)
  | legacyNumber (token : String)
  deriving DecidableEq, Repr

/-- A refusal: the 1-based number of the line and what is wrong with it. -/
structure Refusal where
  line : Nat
  why : Why
  deriving DecidableEq, Repr

/-- The protocol version this module reads and writes. -/
def version : Nat := 1

/-! ## Lines -/

def splitAux : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: cs, cur => if c = '\n' then String.ofList cur.reverse :: splitAux cs [] else splitAux cs (c :: cur)

/-- The lines of a text, cut at each newline; a text ending in a newline ends in an empty line. -/
def splitLines (s : String) : List String := splitAux s.toList []

/-- Each line followed by a newline. -/
def joinLines : List String → String
  | [] => ""
  | l :: ls => l ++ "\n" ++ joinLines ls

/-- A line of nothing but whitespace is blank. -/
def isBlank (l : String) : Bool := l.toList.all Char.isWhitespace

theorem splitAux_line (l : List Char) (cur rest : List Char) (h : '\n' ∉ l) :
    splitAux (l ++ '\n' :: rest) cur = String.ofList (cur.reverse ++ l) :: splitAux rest [] := by
  induction l generalizing cur with
  | nil => simp [splitAux]
  | cons c cs ih =>
    have hc : c ≠ '\n' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : '\n' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [splitAux, hc, ih _ hcs]

theorem splitLines_joinLines (ls : List String) (h : ∀ l ∈ ls, '\n' ∉ l.toList) :
    splitLines (joinLines ls) = ls ++ [""] := by
  unfold splitLines
  induction ls with
  | nil => simp [joinLines, splitAux]
  | cons l ls ih =>
    have h1 : '\n' ∉ l.toList := h l List.mem_cons_self
    have h2 : ∀ x ∈ ls, '\n' ∉ x.toList := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : (joinLines (l :: ls)).toList = l.toList ++ '\n' :: (joinLines ls).toList := by
      simp [joinLines]
    rw [e, splitAux_line _ _ _ h1]
    simp [ih h2]

/-! ## Decoding lines -/

/-- Read one line: blank is `none`; not JSON, or JSON that `f` refuses, is a refusal at line `n`. -/
def decodeLine {α : Type} (p : String → Except String Json) (f : Json → Except Why α) (n : Nat) (l : String) :
    Except Refusal (Option α) :=
  if isBlank l then .ok none
  else match p l with
    | .error m => .error ⟨n, .notJson m⟩
    | .ok j => match f j with
      | .error w => .error ⟨n, w⟩
      | .ok a => .ok (some a)

/-- Read lines numbered from `n`; the first bad line is the refusal; each item keeps its line number. -/
def decodeLines {α : Type} (p : String → Except String Json) (f : Json → Except Why α) :
    Nat → List String → Except Refusal (List (Nat × α))
  | _, [] => .ok []
  | n, l :: ls =>
    match decodeLine p f n l with
    | .error e => .error e
    | .ok none => decodeLines p f (n + 1) ls
    | .ok (some a) =>
      match decodeLines p f (n + 1) ls with
      | .error e => .error e
      | .ok r => .ok ((n, a) :: r)

/-- Refuse a repeated key (the second occurrence, at its own line). -/
def dupCheck {α : Type} (key : α → String) : List String → List (Nat × α) → Except Refusal (List α)
  | _, [] => .ok []
  | seen, (n, a) :: rest =>
    if key a ∈ seen then .error ⟨n, .duplicate (key a)⟩
    else match dupCheck key (key a :: seen) rest with
      | .error e => .error e
      | .ok r => .ok (a :: r)

/-- The items with the line numbers `n`, `n+1`, ... . -/
def indexed {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, a :: as => (n, a) :: indexed (n + 1) as

/-- Read a text whose lines are objects: every item, no key check. -/
def decodeText {α : Type} (p : String → Except String Json) (f : Json → Except Why α) (text : String) :
    Except Refusal (List (Nat × α)) :=
  decodeLines p f 1 (splitLines text)

theorem decodeLine_error_line {α : Type} (p : String → Except String Json) (f : Json → Except Why α) (n : Nat)
    (l : String) (e : Refusal) (h : decodeLine p f n l = .error e) : e.line = n := by
  unfold decodeLine at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

theorem decodeLines_append {α : Type} (p : String → Except String Json) (f : Json → Except Why α) :
    ∀ (n : Nat) (ls₁ ls₂ : List String) (xs : List (Nat × α)),
      decodeLines p f n ls₁ = .ok xs →
      decodeLines p f n (ls₁ ++ ls₂) =
        (match decodeLines p f (n + ls₁.length) ls₂ with
          | .error e => .error e
          | .ok r => .ok (xs ++ r))
  | n, [], ls₂, xs, h => by
    simp only [decodeLines] at h
    cases h
    cases hd : decodeLines p f n ls₂ <;> simp [hd]
  | n, l :: ls₁, ls₂, xs, h => by
    simp only [decodeLines] at h
    simp only [List.cons_append, decodeLines]
    have e : n + (l :: ls₁).length = (n + 1) + ls₁.length := by simp; omega
    rw [e]
    cases hl : decodeLine p f n l with
    | error e => rw [hl] at h; cases h
    | ok o =>
      rw [hl] at h
      cases o with
      | none => exact decodeLines_append p f (n + 1) ls₁ ls₂ xs h
      | some a =>
        cases hr : decodeLines p f (n + 1) ls₁ with
        | error e => rw [hr] at h; cases h
        | ok r =>
          rw [hr] at h
          cases h
          have := decodeLines_append p f (n + 1) ls₁ ls₂ r hr
          rw [this]
          cases decodeLines p f ((n + 1) + ls₁.length) ls₂ <;> simp

/-- A bad line after good ones is refused with ITS OWN number: the first line's number plus the lines before it. -/
theorem decodeReadings_names_line_general {α : Type} (p : String → Except String Json) (f : Json → Except Why α)
    (n : Nat) (ls₁ : List String) (l : String) (rest : List String) (xs : List (Nat × α)) (e : Refusal)
    (hgood : decodeLines p f n ls₁ = .ok xs) (hbad : decodeLine p f (n + ls₁.length) l = .error e) :
    decodeLines p f n (ls₁ ++ l :: rest) = .error e ∧ e.line = n + ls₁.length := by
  refine ⟨?_, decodeLine_error_line p f _ l e hbad⟩
  rw [decodeLines_append p f n ls₁ (l :: rest) xs hgood]
  simp [decodeLines, hbad]

theorem decodeLines_blank {α : Type} (p : String → Except String Json) (f : Json → Except Why α) (n : Nat) :
    decodeLines p f n [""] = .ok [] := by
  simp [decodeLines, decodeLine, isBlank]

theorem decodeLines_append_blank {α : Type} (p : String → Except String Json) (f : Json → Except Why α) :
    ∀ (n : Nat) (ls : List String),
      decodeLines p f n (ls ++ [""]) = decodeLines p f n ls
  | n, [] => by simp [decodeLines_blank]; rfl
  | n, l :: ls => by
    simp only [List.cons_append, decodeLines]
    rw [decodeLines_append_blank p f (n + 1) ls]

theorem dupCheck_refuses_seen {α : Type} (key : α → String) (seen : List String) (n : Nat) (a : α)
    (rest : List (Nat × α)) (h : key a ∈ seen) :
    dupCheck key seen ((n, a) :: rest) = .error ⟨n, .duplicate (key a)⟩ := by
  simp [dupCheck, h]

theorem dupCheck_ok {α : Type} (key : α → String) :
    ∀ (as : List α) (seen : List String) (n : Nat),
      (∀ a ∈ as, key a ∉ seen) → (as.map key).Nodup →
      dupCheck key seen (indexed n as) = .ok as
  | [], seen, n, _, _ => by simp [indexed, dupCheck]
  | a :: as, seen, n, h1, h2 => by
    have ha : key a ∉ seen := h1 a List.mem_cons_self
    have h2' : (key a :: as.map key).Nodup := h2
    have hnd := List.nodup_cons.mp h2'
    have h1' : ∀ b ∈ as, key b ∉ (key a :: seen) := by
      intro b hb hm
      rcases List.mem_cons.mp hm with e | e
      · exact hnd.1 (List.mem_map.mpr ⟨b, hb, e⟩)
      · exact h1 b (List.mem_cons_of_mem _ hb) e
    have := dupCheck_ok key as (key a :: seen) (n + 1) h1' hnd.2
    simp [indexed, dupCheck, ha, this]

/-- Any list with a repeated key is refused (by whichever occurrence comes second). -/
theorem dupCheck_refuses_any {α : Type} (key : α → String) :
    ∀ (as : List α) (seen : List String) (n : Nat),
      seen.Nodup → ¬ ((as.map key) ++ seen).Nodup →
      ∃ e, dupCheck key seen (indexed n as) = .error e
  | [], seen, n, hs, h => absurd (by simpa using hs) h
  | a :: as, seen, n, hs, h => by
    by_cases ha : key a ∈ seen
    · exact ⟨_, dupCheck_refuses_seen key seen n a _ ha⟩
    · have hs' : (key a :: seen).Nodup := List.nodup_cons.mpr ⟨ha, hs⟩
      have h' : ¬ ((as.map key) ++ (key a :: seen)).Nodup := by
        intro hn
        apply h
        have hp : ((as.map key) ++ (key a :: seen)).Perm ((key a :: as.map key) ++ seen) := by
          simp
        simp only [List.map_cons]
        exact hp.nodup_iff.mp hn
      obtain ⟨e, he⟩ := dupCheck_refuses_any key as (key a :: seen) (n + 1) hs' h'
      refine ⟨e, ?_⟩
      simp [indexed, dupCheck, ha, he]

/-! ## Fields of an object -/

def natJ (n : Nat) : Json := Json.num (JsonNumber.fromNat n)

def optNatJ : Option Nat → Json
  | none => Json.null
  | some n => natJ n

def optStrJ : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- A required key of an object. -/
def field (j : Json) (k : String) : Except Why Json :=
  match j with
  | .obj _ => match j.getObjVal? k with
    | .ok v => .ok v
    | .error _ => .error (.missingKey k)
  | _ => .error .notObject

/-- An optional key: absent or null is `none`. -/
def optField (j : Json) (k : String) : Except Why (Option Json) :=
  match j with
  | .obj _ => match j.getObjVal? k with
    | .error _ => .ok none
    | .ok Json.null => .ok none
    | .ok v => .ok (some v)
  | _ => .error .notObject

def natField (j : Json) (k : String) : Except Why Nat :=
  match field j k with
  | .error e => .error e
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

def strField (j : Json) (k : String) : Except Why String :=
  match field j k with
  | .error e => .error e
  | .ok v => match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType k)

def optNatField (j : Json) (k : String) : Except Why (Option Nat) :=
  match optField j k with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some v) => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType k)

def optStrField (j : Json) (k : String) : Except Why (Option String) :=
  match optField j k with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some v) => match v.getStr? with
    | .ok s => .ok (some s)
    | .error _ => .error (.wrongType k)

/-- The protocol version of an object: absent, mistyped or not 1 is a typed refusal. -/
def checkVersion (j : Json) : Except Why Unit :=
  match natField j "v" with
  | .error e => .error e
  | .ok n => if n = version then .ok () else .error (.unknownVersion n)

def directionWord : Direction → String
  | .higher => "higher"
  | .lower => "lower"

def eventWord : Event → String
  | .banked => "banked"
  | .added => "added"
  | .reset => "reset"

def directionOf (w : String) : Option Direction :=
  if w = "higher" then some .higher else if w = "lower" then some .lower else none

def eventOf (w : String) : Option Event :=
  if w = "banked" then some .banked else if w = "added" then some .added else if w = "reset" then some .reset else none

/-! ## Objects of the three formats -/

def readingJson (r : Reading) : Json :=
  Json.mkObj ([("v", natJ version), ("metric", Json.str r.metric), ("value", natJ r.value)] ++
    (match r.unit with
      | none => []
      | some u => [("unit", Json.str u)]))

def readingOfJson (j : Json) : Except Why Reading :=
  match checkVersion j with
  | .error e => .error e
  | .ok _ =>
    match strField j "metric" with
    | .error e => .error e
    | .ok m =>
      match natField j "value" with
      | .error e => .error e
      | .ok v =>
        match optStrField j "unit" with
        | .error e => .error e
        | .ok u => .ok { metric := m, value := v, unit := u }

def floorJson (f : Floor) : Json :=
  Json.mkObj [("v", natJ version), ("metric", Json.str f.metric), ("direction", Json.str (directionWord f.direction)),
    ("floor", natJ f.floor)]

def floorOfJson (j : Json) : Except Why Floor :=
  match checkVersion j with
  | .error e => .error e
  | .ok _ =>
    match strField j "metric" with
    | .error e => .error e
    | .ok m =>
      match strField j "direction" with
      | .error e => .error e
      | .ok w =>
        match directionOf w with
        | none => .error (.unknownWord "direction" w)
        | some d =>
          match natField j "floor" with
          | .error e => .error e
          | .ok n => .ok { metric := m, direction := d, floor := n }

def entryJson (e : Entry) : Json :=
  Json.mkObj [("v", natJ version), ("at", natJ e.at_), ("metric", Json.str e.metric),
    ("event", Json.str (eventWord e.event)), ("before", optNatJ e.before), ("after", optNatJ e.after),
    ("reason", optStrJ e.reason), ("author", optStrJ e.author)]

def entryOfJson (j : Json) : Except Why Entry :=
  match checkVersion j with
  | .error e => .error e
  | .ok _ =>
    match natField j "at" with
    | .error e => .error e
    | .ok t =>
      match strField j "metric" with
      | .error e => .error e
      | .ok m =>
        match strField j "event" with
        | .error e => .error e
        | .ok w =>
          match eventOf w with
          | none => .error (.unknownWord "event" w)
          | some ev =>
            match optNatField j "before" with
            | .error e => .error e
            | .ok b =>
              match optNatField j "after" with
              | .error e => .error e
              | .ok a =>
                match optStrField j "reason" with
                | .error e => .error e
                | .ok rs =>
                  match optStrField j "author" with
                  | .error e => .error e
                  | .ok au => .ok { at_ := t, metric := m, event := ev, before := b, after := a, reason := rs, author := au }

private theorem getNat?_natJ (n : Nat) : (natJ n).getNat? = .ok n := rfl
private theorem getNat?_num_ofNat (n : Nat) : (Json.num ⟨(n : Int), 0⟩).getNat? = .ok n := rfl

private theorem optField_obj_none (k : String) (m : SMap Json)
    (h : m.get? k = none) : optField (Json.obj m) k = .ok none := by
  simp [optField, Json.getObjVal?, h]; rfl

theorem readingOfJson_readingJson (r : Reading) : readingOfJson (readingJson r) = .ok r := by
  obtain ⟨m, v, u⟩ := r
  cases u
  · have hunit : optField (Json.obj { entries := [("metric", Json.str m), ("v", natJ 1), ("value", natJ v)] }) "unit" = .ok none :=
      optField_obj_none "unit" _ rfl
    simp +decide [readingOfJson, readingJson, checkVersion, natField, strField, optStrField,
      field, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, getNat?_natJ, Json.getStr?,
      pure, Except.pure, hunit]
  · simp +decide [readingOfJson, readingJson, checkVersion, natField, strField, optStrField,
      field, optField, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, getNat?_natJ, Json.getStr?,
      pure, Except.pure]

theorem floorOfJson_floorJson (f : Floor) : floorOfJson (floorJson f) = .ok f := by
  obtain ⟨m, d, n⟩ := f
  cases d <;> simp +decide [floorOfJson, floorJson, checkVersion, natField, strField, field,
    directionWord, directionOf, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
    SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, getNat?_natJ, Json.getStr?,
    pure, Except.pure]

theorem entryOfJson_entryJson (e : Entry) : entryOfJson (entryJson e) = .ok e := by
  obtain ⟨t, m, ev, b, a, r, au⟩ := e
  have hv : natField (entryJson ⟨t, m, ev, b, a, r, au⟩) "v" = .ok 1 := by
    simp +decide [entryJson, natField, field, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, getNat?_natJ, pure, Except.pure]
  have ht : natField (entryJson ⟨t, m, ev, b, a, r, au⟩) "at" = .ok t := by
    simp +decide [entryJson, natField, field, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, getNat?_natJ, pure, Except.pure]
  have hm : strField (entryJson ⟨t, m, ev, b, a, r, au⟩) "metric" = .ok m := by
    simp +decide [entryJson, strField, field, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, Json.getStr?, pure, Except.pure]
  have he : strField (entryJson ⟨t, m, ev, b, a, r, au⟩) "event" = .ok (eventWord ev) := by
    simp +decide [entryJson, strField, field, version, Json.mkObj, SMap.ofList, SMap.insert, SMap.empty,
      SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, Json.getStr?, pure, Except.pure]
  have hev : eventOf (eventWord ev) = some ev := by cases ev <;> rfl
  have hb : optNatField (entryJson ⟨t, m, ev, b, a, r, au⟩) "before" = .ok b := by
    cases b <;> simp +decide [entryJson, optNatField, optField, optNatJ, natJ, JsonNumber.fromNat, version,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, Json.getObjVal?, SMap.get?,
      SMap.lookup, getNat?_num_ofNat, pure, Except.pure]
  have ha : optNatField (entryJson ⟨t, m, ev, b, a, r, au⟩) "after" = .ok a := by
    cases a <;> simp +decide [entryJson, optNatField, optField, optNatJ, natJ, JsonNumber.fromNat, version,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, Json.getObjVal?, SMap.get?,
      SMap.lookup, getNat?_num_ofNat, pure, Except.pure]
  have hr : optStrField (entryJson ⟨t, m, ev, b, a, r, au⟩) "reason" = .ok r := by
    cases r <;> simp +decide [entryJson, optStrField, optField, optStrJ, version, Json.mkObj, SMap.ofList,
      SMap.insert, SMap.empty, SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, Json.getStr?,
      pure, Except.pure]
  have hu : optStrField (entryJson ⟨t, m, ev, b, a, r, au⟩) "author" = .ok au := by
    cases au <;> simp +decide [entryJson, optStrField, optField, optStrJ, version, Json.mkObj, SMap.ofList,
      SMap.insert, SMap.empty, SMap.insertEntry, Json.getObjVal?, SMap.get?, SMap.lookup, Json.getStr?,
      pure, Except.pure]
  simp only [entryOfJson, checkVersion, hv, ht, hm, he, hev, hb, ha, hr, hu, version]
  simp

/-! ## The order of a baseline -/

/-- The order of a baseline: `f` may come before `g` when `f`'s metric name is not after `g`'s. -/
def floorLe (f g : Floor) : Bool := decide (f.metric ≤ g.metric)

/-- `floorLe` is a total preorder (the hypothesis of the core sort's sortedness theorem). -/
theorem floorLe_totalPre : SortCore.TotalPre floorLe where
  trans a b c hab hbc := by
    simp only [floorLe, decide_eq_true_eq] at hab hbc ⊢
    exact Std.le_trans hab hbc
  total a b := by
    simp only [floorLe, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total

/-- A baseline in the order of its metrics' names (the core's stable merge sort). -/
def sortFloors (l : List Floor) : List Floor := SortCore.sortBy floorLe l

theorem sortFloors_perm (l : List Floor) : (sortFloors l).Perm l := SortCore.sortBy_perm floorLe l

/-- The encoding of a baseline is in the order of the metrics' names: a file is diff-friendly. -/
theorem encodeBaseline_sorted (b : Baseline) : (sortFloors b).Pairwise (fun f g => f.metric ≤ g.metric) :=
  (SortCore.sortBy_sorted floorLe_totalPre b).imp (fun h => by simpa [floorLe] using h)

example : (sortFloors [⟨"b", .lower, 2⟩, ⟨"a", .higher, 1⟩]).map (·.metric) = ["a", "b"] := by
  simp [sortFloors, SortCore.sortBy, floorLe]

/-! ## The three formats, over any parser and renderer -/

/-- The written line reads back to its object, holds no newline and is not blank. -/
def LineOK (p : String → Except String Json) (render : Json → String) (j : Json) : Prop :=
  p (render j) = .ok j ∧ '\n' ∉ (render j).toList ∧ isBlank (render j) = false

def encodeWith {α : Type} (render : Json → String) (toJ : α → Json) (as : List α) : String :=
  joinLines (as.map (fun a => render (toJ a)))

theorem decodeWith_encodeWith {α : Type} (p : String → Except String Json) (render : Json → String)
    (f : Json → Except Why α) (toJ : α → Json) (as : List α)
    (hf : ∀ a ∈ as, f (toJ a) = .ok a) (hl : ∀ a ∈ as, LineOK p render (toJ a)) :
    decodeText p f (encodeWith render toJ as) = .ok (indexed 1 as) := by
  have hnl : ∀ l ∈ as.map (fun a => render (toJ a)), '\n' ∉ l.toList := by
    intro l hl'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl'
    exact (hl a ha).2.1
  unfold decodeText encodeWith
  rw [splitLines_joinLines _ hnl, decodeLines_append_blank]
  have key : ∀ (n : Nat) (as : List α), (∀ a ∈ as, f (toJ a) = .ok a) → (∀ a ∈ as, LineOK p render (toJ a)) →
      decodeLines p f n (as.map (fun a => render (toJ a))) = .ok (indexed n as) := by
    intro n as
    induction as generalizing n with
    | nil => intro _ _; simp [decodeLines, indexed]
    | cons a as ih =>
      intro h1 h2
      have ha := h2 a List.mem_cons_self
      have := ih (n + 1) (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, decodeLines, decodeLine, ha.2.2, ha.1, h1 a List.mem_cons_self, this, indexed]
      simp
  exact key 1 as hf hl

/-! ### The provider protocol -/

def decodeReadingsWith (p : String → Except String Json) (text : String) : Except Refusal (List Reading) :=
  match decodeText p readingOfJson text with
  | .error e => .error e
  | .ok xs => dupCheck Reading.metric [] xs

def encodeReadingsWith (render : Json → String) (rs : List Reading) : String :=
  encodeWith render readingJson rs

/-- The provider protocol: a text of readings, one object per line. -/
def decodeReadings (text : String) : Except Refusal (List Reading) := decodeReadingsWith Json.parse text

/-- One reading as its line (no newline). -/
def encodeReading (r : Reading) : String := (readingJson r).compress

/-- Readings as a text, each line ended by a newline. -/
def encodeReadings (rs : List Reading) : String := encodeReadingsWith Json.compress rs

/-- The round trip: any parser and renderer faithful on the lines written give the readings back (their metrics distinct). -/
theorem decode_encode_readings (p : String → Except String Json) (render : Json → String) (rs : List Reading)
    (hok : ∀ r ∈ rs, LineOK p render (readingJson r)) (hnd : (rs.map Reading.metric).Nodup) :
    decodeReadingsWith p (encodeReadingsWith render rs) = .ok rs := by
  unfold decodeReadingsWith encodeReadingsWith
  rw [decodeWith_encodeWith p render readingOfJson readingJson rs (fun r _ => readingOfJson_readingJson r) hok]
  exact dupCheck_ok _ rs [] 1 (by simp) hnd

/-- The same for the real parser and renderer, given their faithfulness on these lines. -/
theorem decode_encode_readings_real (rs : List Reading)
    (hok : ∀ r ∈ rs, LineOK Json.parse Json.compress (readingJson r)) (hnd : (rs.map Reading.metric).Nodup) :
    decodeReadings (encodeReadings rs) = .ok rs :=
  decode_encode_readings Json.parse Json.compress rs hok hnd

/-- A repeated metric is refused, naming the line of the second. -/
theorem decodeReadings_refuses_duplicate (p : String → Except String Json) (render : Json → String)
    (r r' : Reading) (hm : r'.metric = r.metric)
    (h1 : LineOK p render (readingJson r)) (h2 : LineOK p render (readingJson r')) :
    decodeReadingsWith p (encodeReadingsWith render [r, r']) = .error ⟨2, .duplicate r.metric⟩ := by
  unfold decodeReadingsWith encodeReadingsWith
  have := decodeWith_encodeWith p render readingOfJson readingJson [r, r'] (fun r _ => readingOfJson_readingJson r)
    (by intro a ha; rcases List.mem_cons.mp ha with e | e
        · exact e ▸ h1
        · simp at e; exact e ▸ h2)
  rw [this]
  simp [indexed, dupCheck, hm]

/-- A line whose version is not 1 is refused with the version it names (the first line here). -/
theorem decodeReadings_refuses_unknown_version (p : String → Except String Json) (text : String) (l : String)
    (rest : List String) (j : Json) (v : Nat) (hsplit : splitLines text = l :: rest) (hb : isBlank l = false)
    (hp : p l = .ok j) (hv : natField j "v" = .ok v) (hne : v ≠ version) :
    decodeReadingsWith p text = .error ⟨1, .unknownVersion v⟩ := by
  unfold decodeReadingsWith decodeText
  rw [hsplit]
  simp [decodeLines, decodeLine, hb, hp, readingOfJson, checkVersion, hv, hne]

/-- A bad line after good ones is refused with its own 1-based number. -/
theorem decodeReadings_names_line (p : String → Except String Json) (ls₁ : List String) (l : String)
    (rest : List String) (xs : List (Nat × Reading)) (e : Refusal)
    (hgood : decodeLines p readingOfJson 1 ls₁ = .ok xs) (hbad : decodeLine p readingOfJson (1 + ls₁.length) l = .error e) :
    decodeLines p readingOfJson 1 (ls₁ ++ l :: rest) = .error e ∧ e.line = 1 + ls₁.length :=
  decodeReadings_names_line_general p readingOfJson 1 ls₁ l rest xs e hgood hbad

/-! ### The baseline file -/

def decodeBaselineWith (p : String → Except String Json) (text : String) : Except Refusal Baseline :=
  match decodeText p floorOfJson text with
  | .error e => .error e
  | .ok xs => dupCheck Floor.metric [] xs

def encodeBaselineWith (render : Json → String) (b : Baseline) : String :=
  encodeWith render floorJson (sortFloors b)

def decodeBaseline (text : String) : Except Refusal Baseline := decodeBaselineWith Json.parse text

/-- A baseline as a text, in the order of the metrics' names. -/
def encodeBaseline (b : Baseline) : String := encodeBaselineWith Json.compress b

/-- The round trip: the floors come back in the order of their metrics (the metrics distinct). -/
theorem decode_encode_baseline (p : String → Except String Json) (render : Json → String) (b : Baseline)
    (hok : ∀ f ∈ b, LineOK p render (floorJson f)) (hnd : (b.map Floor.metric).Nodup) :
    decodeBaselineWith p (encodeBaselineWith render b) = .ok (sortFloors b) := by
  unfold decodeBaselineWith encodeBaselineWith
  have hperm := sortFloors_perm b
  rw [decodeWith_encodeWith p render floorOfJson floorJson (sortFloors b) (fun f _ => floorOfJson_floorJson f)
    (fun f hf => hok f (hperm.subset hf))]
  exact dupCheck_ok _ _ [] 1 (by simp) ((hperm.map Floor.metric).nodup_iff.mpr hnd)

/-! ### The history file -/

def decodeHistoryWith (p : String → Except String Json) (text : String) : Except Refusal (List Entry) :=
  match decodeText p entryOfJson text with
  | .error e => .error e
  | .ok xs => .ok (xs.map (·.2))

def encodeHistoryWith (render : Json → String) (h : List Entry) : String :=
  encodeWith render entryJson h

def decodeHistory (text : String) : Except Refusal (List Entry) := decodeHistoryWith Json.parse text

/-- A history as a text, in the order given (a series: append-only). -/
def encodeHistory (h : List Entry) : String := encodeHistoryWith Json.compress h

theorem indexed_map_snd {α : Type} : ∀ (n : Nat) (as : List α), (indexed n as).map (·.2) = as
  | _, [] => rfl
  | n, a :: as => by simp [indexed, indexed_map_snd (n + 1) as]

/-- The round trip, for every history (a metric appears many times in a series). -/
theorem decode_encode_history (p : String → Except String Json) (render : Json → String) (h : List Entry)
    (hok : ∀ e ∈ h, LineOK p render (entryJson e)) :
    decodeHistoryWith p (encodeHistoryWith render h) = .ok h := by
  unfold decodeHistoryWith encodeHistoryWith
  rw [decodeWith_encodeWith p render entryOfJson entryJson h (fun e _ => entryOfJson_entryJson e) hok]
  simp [indexed_map_snd]

/-! ## Migration of today's baseline -/

def wordsAux : List Char → List Char → List String
  | [], cur => if cur = [] then [] else [String.ofList cur.reverse]
  | c :: cs, cur =>
    if c.isWhitespace then
      (if cur = [] then wordsAux cs [] else String.ofList cur.reverse :: wordsAux cs [])
    else wordsAux cs (c :: cur)

/-- The whitespace-separated words of a line. -/
def words (l : String) : List String := wordsAux l.toList []

def digitsAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digitsAux cs (acc * 10 + (c.toNat - 48)) else none

/-- A natural number written in decimal digits (at least one). -/
def natOfWord (w : String) : Option Nat :=
  match w.toList with
  | [] => none
  | cs => digitsAux cs 0

def isComment (w : String) : Bool :=
  match w.toList with
  | '#' :: _ => true
  | _ => false

/-- One legacy line `name share deciding [ignored...]`; a comment or blank line gives no floors. -/
def legacyLine (n : Nat) (l : String) : Except Refusal Baseline :=
  match words l with
  | [] => .ok []
  | w :: ws =>
    if isComment w then .ok []
    else match ws with
      | s :: d :: _ =>
        match natOfWord s with
        | none => .error ⟨n, .legacyNumber s⟩
        | some sv =>
          match natOfWord d with
          | none => .error ⟨n, .legacyNumber d⟩
          | some dv => .ok [⟨w ++ ".specified", .higher, sv⟩, ⟨w ++ ".deciding", .lower, dv⟩]
      | _ => .error ⟨n, .legacyFields (ws.length + 1)⟩

def legacyLines : Nat → List String → Except Refusal (List (Nat × Floor))
  | _, [] => .ok []
  | n, l :: ls =>
    match legacyLine n l with
    | .error e => .error e
    | .ok fs =>
      match legacyLines (n + 1) ls with
      | .error e => .error e
      | .ok rest => .ok (fs.map (fun f => (n, f)) ++ rest)

/-- Today's baseline text (`name share deciding`, `#` comments) as floors `NAME.specified` (higher) and `NAME.deciding` (lower), in file order; a repeated name is refused. -/
def fromLegacy (text : String) : Except Refusal Baseline :=
  match legacyLines 1 (splitLines text) with
  | .error e => .error e
  | .ok xs => dupCheck Floor.metric [] xs

set_option maxRecDepth 100000 in
/-- The migration pinned: `scripts/scoreboard-baseline.txt` as it stood, floor by floor. -/
theorem fromLegacy_example :
    fromLegacy "# name  specified-share(hundredths of a percent)  deciding-nodes   (a floor: it moves only toward better; scripts/scoreboard.sh --write)\nlung-agent 8038 0\nlung-orchestrate 8279 0\nlung-dispatch 7629 0\nlung-queue 6174 0\nlung-work 6424 0\nlung-serve 7480 0\nlung-protected 9004 0\n"
      = .ok [⟨"lung-agent.specified", .higher, 8038⟩, ⟨"lung-agent.deciding", .lower, 0⟩,
             ⟨"lung-orchestrate.specified", .higher, 8279⟩, ⟨"lung-orchestrate.deciding", .lower, 0⟩,
             ⟨"lung-dispatch.specified", .higher, 7629⟩, ⟨"lung-dispatch.deciding", .lower, 0⟩,
             ⟨"lung-queue.specified", .higher, 6174⟩, ⟨"lung-queue.deciding", .lower, 0⟩,
             ⟨"lung-work.specified", .higher, 6424⟩, ⟨"lung-work.deciding", .lower, 0⟩,
             ⟨"lung-serve.specified", .higher, 7480⟩, ⟨"lung-serve.deciding", .lower, 0⟩,
             ⟨"lung-protected.specified", .higher, 9004⟩, ⟨"lung-protected.deciding", .lower, 0⟩] := by
  rfl

/-! ## Witnesses

The hypotheses of the round trips are met: a TABLE parser and renderer (a toy pair faithful on the lines it lists) satisfy `LineOK` for concrete readings, floors and entries; and the real pair reads back what it writes, checked by `#guard` on concrete values (the trusted fact above). -/

/-- A toy renderer: a line named by an object's metric and its number (`value`, `at` or `floor`). -/
def tableRender (j : Json) : String :=
  (match (j.getObjValD "metric").getStr? with | .ok m => m | .error _ => "?") ++ "#" ++
    (match (j.getObjValD "value").getNat? with
      | .ok n => toString n
      | .error _ => match (j.getObjValD "at").getNat? with
        | .ok n => toString n
        | .error _ => match (j.getObjValD "floor").getNat? with
          | .ok n => toString n
          | .error _ => "?")

/-- A toy parser: the object of the table whose line this is. -/
def tableParse (t : List Json) (s : String) : Except String Json :=
  match t.find? (fun x => tableRender x == s) with
  | some x => .ok x
  | none => .error "unknown line"

def wR1 : Reading := { metric := "cov", value := 91, unit := some "%" }
def wR2 : Reading := { metric := "size", value := 4096 }
def wF1 : Floor := { metric := "size", direction := .lower, floor := 4000 }
def wF2 : Floor := { metric := "cov", direction := .higher, floor := 90 }
def wE1 : Entry := { at_ := 7, metric := "cov", event := .banked, before := some 90, after := some 91, reason := none, author := none }
def wE2 : Entry := { at_ := 9, metric := "cov", event := .reset, before := some 91, after := some 85, reason := some "rewrite", author := some "dt" }

def wTable : List Json :=
  [readingJson wR1, readingJson wR2, floorJson wF1, floorJson wF2, entryJson wE1, entryJson wE2,
   readingJson { wR2 with metric := "cov" }, Json.mkObj [("v", natJ 2), ("metric", Json.str "cov"), ("value", natJ 1)]]

theorem wReadingsOK : ∀ r ∈ [wR1, wR2], LineOK (tableParse wTable) tableRender (readingJson r) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, by decide, rfl⟩

theorem wFloorsOK : ∀ f ∈ [wF1, wF2], LineOK (tableParse wTable) tableRender (floorJson f) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨rfl, by decide, rfl⟩

theorem wEntriesOK : ∀ e ∈ [wE1, wE2], LineOK (tableParse wTable) tableRender (entryJson e) := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨rfl, by decide, rfl⟩

/-- Witness: `decode_encode_readings` on the toy pair. -/
example : decodeReadingsWith (tableParse wTable) (encodeReadingsWith tableRender [wR1, wR2]) = .ok [wR1, wR2] :=
  decode_encode_readings _ _ _ wReadingsOK (by decide)

/-- Witness: `decode_encode_baseline` on the toy pair (`wF1` is written first and read back after `wF2`). -/
example : decodeBaselineWith (tableParse wTable) (encodeBaselineWith tableRender [wF1, wF2]) = .ok [wF2, wF1] := by
  have := decode_encode_baseline (tableParse wTable) tableRender [wF1, wF2] wFloorsOK (by decide)
  rw [this]
  simp [sortFloors, SortCore.sortBy, floorLe, wF1, wF2]

/-- Witness: `decode_encode_history` on the toy pair. -/
example : decodeHistoryWith (tableParse wTable) (encodeHistoryWith tableRender [wE1, wE2]) = .ok [wE1, wE2] :=
  decode_encode_history _ _ _ wEntriesOK

/-- Witness: `decodeReadings_refuses_duplicate`: the second `cov` is refused at line 2. -/
example : decodeReadingsWith (tableParse wTable) (encodeReadingsWith tableRender [wR1, { wR2 with metric := "cov" }])
    = .error ⟨2, .duplicate "cov"⟩ :=
  decodeReadings_refuses_duplicate _ _ wR1 { wR2 with metric := "cov" } rfl ⟨rfl, by decide, rfl⟩ ⟨rfl, by decide, rfl⟩

/-- Witness: `decodeReadings_refuses_unknown_version` on a line of version 2 (the line `cov#1` of the table). -/
example : decodeReadingsWith (tableParse wTable) "cov#1\ncov#91\n" = .error ⟨1, .unknownVersion 2⟩ :=
  decodeReadings_refuses_unknown_version _ _ "cov#1" ["cov#91", ""]
    (Json.mkObj [("v", natJ 2), ("metric", Json.str "cov"), ("value", natJ 1)]) 2 rfl rfl rfl rfl (by decide)

/-- Witness: `decodeReadings_names_line`: lines 1 and 2 are good (`cov#91`, a blank), line 3 is bad (`nope`): refused at 3. -/
example : decodeLines (tableParse wTable) readingOfJson 1 (["cov#91", ""] ++ "nope#0" :: []) = .error ⟨3, .notJson "unknown line"⟩ ∧
    (Refusal.mk 3 (.notJson "unknown line")).line = 1 + ["cov#91", ""].length :=
  decodeReadings_names_line (tableParse wTable) ["cov#91", ""] "nope#0" [] [(1, wR1)] ⟨3, .notJson "unknown line"⟩ rfl rfl

/-- Witness: `dupCheck_refuses_any`. -/
example : ∃ e, dupCheck Reading.metric [] (indexed 1 [wR1, wR2, { wR1 with value := 3 }]) = .error e :=
  dupCheck_refuses_any _ _ _ _ (by decide) (by decide)

/-- Witness: `splitLines_joinLines`. -/
example : splitLines (joinLines ["a", "b c"]) = ["a", "b c", ""] :=
  splitLines_joinLines _ (by decide)

/-- Witness: the migration refuses a line with a missing number and a repeated name, and reads a comment as nothing. -/
example : (fromLegacy "a 1\n") = .error ⟨1, .legacyFields 2⟩ := rfl
example : (fromLegacy "a 1 0\nb 2 0\na 3 0\n") = .error ⟨3, .duplicate "a.specified"⟩ := rfl
example : (fromLegacy "# only a comment\n\n") = .ok [] := rfl

/-! ### The real parser and renderer (the boundary, checked on concrete values) -/

/-- A result is exactly this value (for `#guard`: `Except` has no `BEq`). -/
def okIs {α : Type} [BEq α] (r : Except Refusal α) (a : α) : Bool :=
  match r with
  | .ok x => x == a
  | .error _ => false

/-- A result is exactly this refusal. -/
def refusedIs {α : Type} (r : Except Refusal α) (e : Refusal) : Bool :=
  match r with
  | .ok _ => false
  | .error x => x == e

#guard okIs (decodeReadings (encodeReadings [wR1, wR2])) [wR1, wR2]
#guard okIs (decodeBaseline (encodeBaseline [wF1, wF2])) [wF2, wF1]
#guard okIs (decodeHistory (encodeHistory [wE1, wE2])) [wE1, wE2]
#guard encodeReading wR2 == "{\"metric\":\"size\",\"v\":1,\"value\":4096}"
#guard okIs (decodeReadings "{\"v\": 1, \"metric\": \"a\", \"value\": 1}\n\n{\"v\": 1, \"metric\": \"b\", \"value\": 2, \"unit\": \"ms\"}\n")
  [{ metric := "a", value := 1 }, { metric := "b", value := 2, unit := some "ms" }]
#guard refusedIs (decodeReadings "{\"v\": 1, \"metric\": \"a\", \"value\": 1}\n\n{\"v\": 1, \"metric\": \"a\", \"value\": \"x\"}\n") ⟨3, .wrongType "value"⟩
#guard refusedIs (decodeReadings "{\"v\": 1, \"metric\": \"a\", \"value\": 1}\n{\"v\": 1, \"metric\": \"a\", \"value\": 2}\n") ⟨2, .duplicate "a"⟩
#guard refusedIs (decodeReadings "{\"v\": 2, \"metric\": \"a\", \"value\": 1}\n") ⟨1, .unknownVersion 2⟩
#guard refusedIs (decodeReadings "{\"metric\": \"a\", \"value\": 1}\n") ⟨1, .missingKey "v"⟩
#guard refusedIs (decodeReadings "{\"v\": 1, \"value\": 1}\n") ⟨1, .missingKey "metric"⟩
#guard refusedIs (decodeReadings "{\"v\": 1, \"metric\": \"a\", \"value\": 1}\n{\"v\": 1, \"metric\": \"b\", \"value\": 2}\n[1]\n") ⟨3, .notObject⟩
#guard refusedIs (decodeBaseline "{\"v\": 1, \"metric\": \"a\", \"direction\": \"up\", \"floor\": 1}\n") ⟨1, .unknownWord "direction" "up"⟩

end LungSpec.ScoreboardFormat
