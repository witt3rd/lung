import LungSpec.Actor
import LeanJson.Compat
/-! # Work-item lifecycle (docs/plan.md S5-19)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

The typed protocol between a parent and the child it commissioned. Terminal states are absorbing; a
child waiting on its parent (needs a decision, paused, out of budget) leaves that state only by a
parent event; and every live item can always be failed, so nothing is stuck forever.
-/
namespace LungSpec

inductive WStatus where
  | commissioned | working | blocked | needsDecision | paused | budgetLimited
  | failed | succeeded
  deriving DecidableEq, Repr

inductive WEvent where
  | start | block | askDecision | exhaust | fail | succeed      -- from the child
  | decide | pause | resume | topUp                              -- from the parent
  deriving DecidableEq, Repr

def WEvent.fromParent : WEvent → Bool
  | .decide | .pause | .resume | .topUp => true
  | _ => false

def WStatus.terminal : WStatus → Bool
  | .failed | .succeeded => true
  | _ => false

/-- The legal transitions; `none` is an illegal event (the item is left unchanged). -/
def wnext : WStatus → WEvent → Option WStatus
  | .commissioned, .start => some .working
  | .commissioned, .fail => some .failed
  | .working, .block => some .blocked
  | .working, .askDecision => some .needsDecision
  | .working, .pause => some .paused
  | .working, .exhaust => some .budgetLimited
  | .working, .fail => some .failed
  | .working, .succeed => some .succeeded
  | .blocked, .resume => some .working
  | .blocked, .fail => some .failed
  | .needsDecision, .decide => some .working
  | .needsDecision, .fail => some .failed
  | .paused, .resume => some .working
  | .paused, .fail => some .failed
  | .budgetLimited, .topUp => some .working
  | .budgetLimited, .fail => some .failed
  | _, _ => none

/-- Total step: an illegal event changes nothing. -/
def wstep (s : WStatus) (e : WEvent) : WStatus := (wnext s e).getD s

/-- Terminal states are absorbing. -/
theorem wterminal_absorbing (s : WStatus) (h : s.terminal = true) (e : WEvent) : wnext s e = none := by
  cases s <;> simp [WStatus.terminal] at h <;> cases e <;> rfl

theorem wstep_terminal (s : WStatus) (h : s.terminal = true) (e : WEvent) : wstep s e = s := by
  simp [wstep, wterminal_absorbing s h e]

/-- Success is only ever reached from working. -/
theorem succeed_only_from_working (s s' : WStatus) (e : WEvent) (h : wnext s e = some s')
    (hs : s' = .succeeded) : s = .working := by
  subst hs; cases s <;> cases e <;> simp [wnext] at h ⊢

/-- A waiting child resumes only by a parent event. -/
theorem waiting_needs_parent (s : WStatus) (e : WEvent)
    (hw : s = .needsDecision ∨ s = .paused ∨ s = .budgetLimited ∨ s = .blocked)
    (h : wnext s e = some .working) : e.fromParent = true := by
  rcases hw with rfl | rfl | rfl | rfl <;> cases e <;> simp [wnext, WEvent.fromParent] at h ⊢

/-- A live item can always be failed: nothing is stuck forever. -/
theorem fail_always_possible (s : WStatus) (h : s.terminal = false) : wnext s .fail ≠ none := by
  cases s <;> simp [WStatus.terminal, wnext] at h ⊢

/-- A new item starts commissioned and is not terminal. -/
theorem commissioned_live : WStatus.commissioned.terminal = false := rfl

end LungSpec

/-! # LungSpec.WorkItem, part two: the pool item, decoded into a typed value (decision 0043, slice 3)

TODAY `pool/claim` reads the item it claimed with one `jq -r` per field over `$item`: `.intent`, `.done_when`, `.files // "discover"`, `.project`, `.mock // "ok"`, and for the router
`{intent: (.intent // ""), route_class: (.route_class // null), route_reasoning: (.route_reasoning // null)}`. A missing `intent`, `done_when` or `project` becomes the STRING `null`
(`jq -r` of null), which then goes into the prompt or names a repository. The writer is `pool/enqueue add`, which stores `project`, `intent`, `done_when`, `files` (always: a string, `discover`
when none), `class`, `priority`, `deps`, `keys`, `needs`, `retries`, and `mock`, `route_class`, `route_reasoning` only when named. The worker uses seven of those; the others
(`class`, `priority`, `deps`, `keys`, `needs`, `retries`, whatever a later writer adds) are ignored. This part of the module STATES the decoding as a pure function,
and `Lung.WorkItemCheck` compares it with the real `jq` expressions of the claim on a fixed corpus.

* `Item`: `intent`, `doneWhen`, `project` (strings), `files`, `mock`, `routeClass`, `routeReasoning` (optional strings).
* `decode`: a JSON object into an `Item`, or a typed `Refusal`: `notObject`, `missing name` (the field is absent or null), `wrongType name` (present, not a string), `badProject name` (not a repository
  name: `validProject`, the rule `pool/enqueue` applies: one path component, letters digits `.` `_` `-`, the first an alphanumeric, no `..`). The fields are read in the order intent, done_when,
  project, files, mock, route_class, route_reasoning; the first refusal is the answer. The three optional-by-jq fields (`files`, `mock`, `route_*`) read as `jq`'s `//` does: absent, null
  and false are none; a string is some. Any other value (true, a number, an array, an object) is `wrongType`: jq would print it, the worker has no use for it.
* `encode`: an `Item` as the object `decode` reads back; a none is written null.

INTENDED differences from jq, each with its own fixture in the suite: a missing (or null) intent, done_when or project is a `Refusal` here and the string `null` there; a field of the wrong type is a
`Refusal` here and its JSON text there; `files: true` is `wrongType` here and the string `true` there.

Proved: `decode_encode` (the round trip, for every item whose project is valid), `decode_refuses_missing_intent`, `decode_ignores_unknown_keys` (adding a member that names none of the seven
fields changes nothing), `files_false_is_none` and `project_refused_with_slash`, each beside a non-vacuity witness.

Not proved: that `Lean.Json.parse` and jq read a text alike (the suite compares them on the corpus). -/
namespace LungSpec.WorkItem
open LeanJson.Compat

/-- Composable engagements step 1: a text reply is not a code assignment.
    Keep the non-code marker so prior dispatchers leave the work pending.
    Neither an old finding nor an incomplete report may enter publication. -/
inductive Delivery | code | report | unsupported deriving BEq, DecidableEq

def delivery (body : Json) : Delivery :=
  match (body.getObjVal? "deliverable").toOption == some (.str "finding"),
        (body.getObjVal? "task_kind").toOption == some (.str "report") with
  | true, true => .report
  | false, false => .code
  | _, _ => .unsupported

theorem report_not_code (body : Json) (h : (body.getObjVal? "deliverable").toOption = some (.str "finding")) :
    delivery body ≠ .code := by
  unfold delivery
  rw [h]
  cases ((body.getObjVal? "task_kind").toOption == some (.str "report")) <;> decide

#guard delivery (Json.mkObj [("deliverable", .str "finding"), ("task_kind", .str "report")]) == .report
#guard delivery (Json.mkObj [("deliverable", .str "finding")]) == .unsupported
#guard delivery (Json.mkObj [("task_kind", .str "report")]) == .unsupported
#guard delivery (Json.mkObj []) == .code

/-- Why an item is refused. -/
inductive Refusal where
  /-- The item is not a JSON object. -/
  | notObject
  /-- The named field is absent or null. -/
  | missing (field : String)
  /-- The named field is present and is not a string. -/
  | wrongType (field : String)
  /-- The project is not a repository name. -/
  | badProject (name : String)
  deriving DecidableEq, Repr

/-- The pool item, as the worker uses it. -/
structure Item where
  /-- The task (`.intent`). -/
  intent : String
  /-- How the work is checked (`.done_when`). -/
  doneWhen : String
  /-- The files the item names (`.files`); none: the worker's own discovery. -/
  files : Option String
  /-- The repository (`.project`). -/
  project : String
  /-- The pilot's mock mode (`.mock`). -/
  mock : Option String
  /-- The model class the item asks for (`.route_class`). -/
  routeClass : Option String
  /-- The reasoning level the item asks for (`.route_reasoning`). -/
  routeReasoning : Option String
  /-- The optional task kind (`.task_kind`), e.g. `"plan_wave"`. -/
  taskKind : Option String := none

/-- A character a repository name may hold after its first: letters, digits, `.`, `_`, `-`. -/
def nameChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- No two dots in a row. -/
def noDotDot : List Char → Bool
  | '.' :: '.' :: _ => false
  | _ :: cs => noDotDot cs
  | [] => true

/-- A repository name: not empty, an alphanumeric first, then name characters, and never `..` (`pool/enqueue`'s rule: one path component). -/
def validProject (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlphanum && cs.all nameChar && noDotDot (c :: cs)

/-- The member of an object, or none when absent. -/
def raw (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A required string: absent or null is `missing`, another type `wrongType`. -/
def reqStr (k : String) : Option Json → Except Refusal String
  | none => .error (.missing k)
  | some Json.null => .error (.missing k)
  | some (Json.str s) => .ok s
  | some _ => .error (.wrongType k)

/-- The project: a required string that is a repository name. -/
def reqProject (j : Option Json) : Except Refusal String :=
  match reqStr "project" j with
  | .ok s => if validProject s then .ok s else .error (.badProject s)
  | .error e => .error e

/-- An optional string, as jq's `//` reads it: absent, null and false are none; a string is some; the rest is `wrongType`. -/
def optStr (k : String) : Option Json → Except Refusal (Option String)
  | none => .ok none
  | some Json.null => .ok none
  | some (Json.bool false) => .ok none
  | some (Json.str s) => .ok (some s)
  | some _ => .error (.wrongType k)

/-- The eight members the worker reads. -/
def known : List String := ["intent", "done_when", "files", "project", "mock", "route_class", "route_reasoning", "task_kind"]

/-- The item from a way to look a member up: the only place the eight names are spelled. -/
def decodeFields (g : String → Option Json) : Except Refusal Item := do
  let intent ← reqStr "intent" (g "intent")
  let doneWhen ← reqStr "done_when" (g "done_when")
  let project ← reqProject (g "project")
  let files ← optStr "files" (g "files")
  let mock ← optStr "mock" (g "mock")
  let routeClass ← optStr "route_class" (g "route_class")
  let routeReasoning ← optStr "route_reasoning" (g "route_reasoning")
  let taskKind ← optStr "task_kind" (g "task_kind")
  pure { intent, doneWhen, files, project, mock, routeClass, routeReasoning, taskKind }

/-- Decode a pool item. -/
def decode (j : Json) : Except Refusal Item :=
  match j with
  | Json.obj _ => decodeFields (raw j)
  | _ => .error .notObject

/-- An optional string as JSON: none is null. -/
def optJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

/-- The item's object, with the `files` member given (so the suite and the proofs can vary it). -/
def build (i : Item) (files : Json) : Json :=
  Json.mkObj
    [("intent", Json.str i.intent), ("done_when", Json.str i.doneWhen), ("files", files), ("project", Json.str i.project),
     ("mock", optJson i.mock), ("route_class", optJson i.routeClass), ("route_reasoning", optJson i.routeReasoning),
     ("task_kind", optJson i.taskKind)]

/-- An item as the object `decode` reads back. -/
def encode (i : Item) : Json := build i (optJson i.files)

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

/-- A key that occurs once in a list of members is found in the object `mkObj` makes of it, with that member's value. -/
theorem mkObj_get (l : List (String × Json)) (k : String) (v : Json)
    (distinct : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq)) (mem : (k, v) ∈ l) :
    (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact distinct.imp fun h heq => h (Std.compare_eq_iff_eq.mpr heq)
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
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd mem)

/-- The item's object holds each of its members under its name. -/
theorem raw_build (i : Item) (fj : Json) :
    raw (build i fj) "intent" = some (Json.str i.intent) ∧ raw (build i fj) "done_when" = some (Json.str i.doneWhen) ∧
    raw (build i fj) "files" = some fj ∧ raw (build i fj) "project" = some (Json.str i.project) ∧
    raw (build i fj) "mock" = some (optJson i.mock) ∧ raw (build i fj) "route_class" = some (optJson i.routeClass) ∧
    raw (build i fj) "route_reasoning" = some (optJson i.routeReasoning) ∧ raw (build i fj) "task_kind" = some (optJson i.taskKind) := by
  have key : ∀ (k : String) (v : Json), (k, v) ∈ [("intent", Json.str i.intent), ("done_when", Json.str i.doneWhen), ("files", fj), ("project", Json.str i.project),
      ("mock", optJson i.mock), ("route_class", optJson i.routeClass), ("route_reasoning", optJson i.routeReasoning),
      ("task_kind", optJson i.taskKind)] →
      raw (build i fj) k = some v := by
    intro k v mem
    unfold raw build
    rw [mkObj_get _ k v (by simp) mem]
    rfl
  refine ⟨key _ _ (by simp), key _ _ (by simp), key _ _ (by simp), key _ _ (by simp), key _ _ (by simp), key _ _ (by simp), key _ _ (by simp), key _ _ (by simp)⟩

/-- A built object is an object: decoding it reads its members. -/
theorem decode_build_eq (i : Item) (fj : Json) : decode (build i fj) = decodeFields (raw (build i fj)) := by
  unfold build Json.mkObj decode
  rfl

/-- Reading a built object gives the item, with the `files` the member reads as. -/
theorem decode_build (i : Item) (fj : Json) (o : Option String) (hv : validProject i.project = true)
    (ho : optStr "files" (some fj) = .ok o) : decode (build i fj) = .ok { i with files := o } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := raw_build i fj
  rw [decode_build_eq]
  unfold decodeFields
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hm : ∀ m : Option String, optStr "mock" (some (optJson m)) = .ok m := by intro m; cases m <;> rfl
  have hc : ∀ m : Option String, optStr "route_class" (some (optJson m)) = .ok m := by intro m; cases m <;> rfl
  have hr : ∀ m : Option String, optStr "route_reasoning" (some (optJson m)) = .ok m := by intro m; cases m <;> rfl
  have htk : ∀ m : Option String, optStr "task_kind" (some (optJson m)) = .ok m := by intro m; cases m <;> rfl
  simp [reqStr, reqProject, ho, hm, hc, hr, htk, hv] <;> rfl

/-- The round trip: an item whose project is a repository name is decoded back from its encoding. -/
theorem decode_encode (i : Item) (hv : validProject i.project = true) : decode (encode i) = .ok i := by
  have ho : optStr "files" (some (optJson i.files)) = .ok i.files := by cases i.files <;> rfl
  have := decode_build i (optJson i.files) i.files hv ho
  simpa [encode] using this

/-- Witness: an item with every member present, and one with none of the optional ones. -/
example : decode (encode ⟨"do it", "it builds", some "a.lean,b.lean", "lung", some "ok", some "fast", some "low", some "plan_wave"⟩)
    = .ok ⟨"do it", "it builds", some "a.lean,b.lean", "lung", some "ok", some "fast", some "low", some "plan_wave"⟩ := decode_encode _ (by decide)

example : decode (encode ⟨"", "", none, "vbm-land.v2", none, none, none, none⟩) = .ok ⟨"", "", none, "vbm-land.v2", none, none, none, none⟩ :=
  decode_encode _ (by decide)

/-- An object without an `intent` member is refused as `missing "intent"`, whatever else it holds. -/
theorem decode_refuses_missing_intent (j : Json) (isObj : ∃ m, j = Json.obj m) (absent : raw j "intent" = none) :
    decode j = .error (.missing "intent") := by
  obtain ⟨m, rfl⟩ := isObj
  unfold decode decodeFields
  rw [absent]
  rfl

/-- Witness: an item with a done_when and a project and nothing else; and the same with `intent: null`. -/
example : decode (Json.mkObj [("done_when", Json.str "d"), ("project", Json.str "lung")]) = .error (.missing "intent") :=
  decode_refuses_missing_intent _ ⟨_, rfl⟩ (by decide)

example : decode (Json.mkObj [("intent", Json.null), ("done_when", Json.str "d"), ("project", Json.str "lung")]) = .error (.missing "intent") := by
  unfold decode decodeFields reqStr raw
  simp [Json.mkObj, Json.getObjVal?]
  rfl

/-- Adding a member that is none of the seven the worker reads changes nothing. -/
theorem decode_ignores_unknown_keys (m : SMap Json) (_wf : m.WF) (k : String) (v : Json)
    (unknown : k ∉ known) : decode (Json.obj (m.insert k v)) = decode (Json.obj m) := by
  have same : ∀ a ∈ known, raw (Json.obj (m.insert k v)) a = raw (Json.obj m) a := by
    intro a ha
    have hne : k ≠ a := fun h => unknown (h ▸ ha)
    unfold raw Json.getObjVal?
    have h1 : (m.insert k v).get? a = m.get? a := lookup_insertEntry_ne (Ne.symm hne) m.entries
    simp only [h1]
  unfold decode decodeFields
  rw [same "intent" (by simp [known]), same "done_when" (by simp [known]), same "files" (by simp [known]), same "project" (by simp [known]),
    same "mock" (by simp [known]), same "route_class" (by simp [known]), same "route_reasoning" (by simp [known]),
    same "task_kind" (by simp [known])]

/-- Witness: a concrete object, the extra key `class` (the work class, which `pool/enqueue` writes and the worker never reads). -/
example : decode (Json.obj ((SMap.empty : SMap Json).insert "class" (Json.str "impl"))) =
    decode (Json.obj (SMap.empty : SMap Json)) :=
  decode_ignores_unknown_keys _ SMap.wf_empty "class" _ (by decide)

/-- A `files` member of false reads as no files, as jq's `.files // "discover"` does. -/
theorem files_false_is_none (i : Item) (hv : validProject i.project = true) :
    decode (build i (Json.bool false)) = .ok { i with files := none } :=
  decode_build i _ none hv rfl

/-- Witness: the item carries `some "x"` in its record and `false` in its object, and the decoded item has none. -/
example : decode (build ⟨"i", "d", some "x", "lung", none, none, none, none⟩ (Json.bool false)) = .ok ⟨"i", "d", none, "lung", none, none, none, none⟩ :=
  files_false_is_none _ (by decide)

/-- A project with a slash in it is refused as not a repository name (whatever the optional members hold). -/
theorem project_refused_with_slash (i : Item) (slash : '/' ∈ i.project.toList) :
    decode (encode i) = .error (.badProject i.project) := by
  have hv : validProject i.project = false := by
    unfold validProject
    generalize i.project.toList = l at slash
    cases l with
    | nil => simp at slash
    | cons c cs =>
      have : '/' = c ∨ '/' ∈ cs := by simpa using slash
      rcases this with rfl | h
      · simp [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit]
      · have : cs.all nameChar = false := by
          apply Bool.eq_false_iff.mpr
          intro hall
          have := (List.all_eq_true.mp hall) '/' h
          simp [nameChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit] at this
        simp [this]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := raw_build i (optJson i.files)
  unfold encode
  rw [decode_build_eq]
  unfold decodeFields
  rw [h1, h2, h4]
  simp [reqStr, reqProject, hv] <;> rfl

/-- Witness: the project `a/b` contains a slash, and an item of it is refused. -/
example : decode (encode ⟨"i", "d", none, "a/b", none, none, none, none⟩) = .error (.badProject "a/b") :=
  project_refused_with_slash _ (by decide)

end LungSpec.WorkItem
