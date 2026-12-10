import LeanJson.Compat
/-! # CauseChange: typed cause-change observation for requeue-once and feeding circuit

Caps audit, slice 13 (K17: `Requeue.plan_never_twice`, `Pace.circuit`): models the typed observation
`"did the cause change since the last block of this kind"` over `(blockKind, mainSha, binarySha)`.

* **The observation** (`Obs`): `blockKind` (the typed outcome kind, compared whole, never prose),
  `mainSha` (`main`'s commit SHA, `Option String`), and `binarySha` (the host binary's SHA, `Option String`).
  Any SHA the boundary cannot observe is `none` (encoded as JSON `null`), never a guess.
* **Cause-change predicate** (`causeChanged`): `true` iff `blockKind` differs OR at least one of
  `mainSha` / `binarySha` is observed in both `prev` and `curr` with distinct values (`changedField`).
  When an observation is missing (`none`), `changedField` returns `false` (fail closed: never claim
  a cause changed without typed evidence).
* **Requeue decision** (`requeueDecision`): replaces the fixed once-only bound when `cause_change` is on.
  First block of a kind (`none`) resubmits; a repeat (`some prev`) resubmits iff `causeChanged prev curr`,
  and otherwise leaves it (`leaveUnchanged`). Unobserved SHAs fail closed (`requeue_unobserved_fails_closed`).
* **Feeding circuit decision** (`circuitDecision`): replaces the fixed two-same-kind halt when `cause_change`
  is on. A `.landed` entry at the head resets to `.feed` (`circuit_landing_resets`); two consecutive
  `.blocked` entries of the same `blockKind` halt (`.halt k`) iff `causeChanged prev curr = false`
  (`circuit_halt_iff`, `circuit_changed_feeds`).
* **JSON wire & fail-closed decoder** (`Obs.toJson`, `Obs.ofJson`): `ofJson_toJson` round-trips, and
  missing or ill-typed fields fail closed (`ofJson_null`, `ofJson_missing_kind`).
* **The default-off switch** (`profileSwitch`, `enabledOf`): `cause_change` / `LUNG_CAUSE_CHANGE=1`
  (default OFF).

Pure: no I/O, no clock, no float, no word list. Unwired (`impl/` does not import it yet); wiring and
any retirement of `Requeue.plan_never_twice` / `Pace.circuit` follow in the wiring step. -/
namespace LungSpec
namespace CauseChange
open LeanJson.Compat

/-! ## Typed cause-change observation -/

/-- Typed observation for a block: the outcome kind, `main`'s SHA, and the host binary's SHA.
`none` for a SHA means the boundary could not observe it (`null` in JSON), never a guess. -/
structure Obs where
  blockKind : String
  mainSha : Option String := none
  binarySha : Option String := none
  deriving DecidableEq, Repr

/-- Encode an optional string as JSON string or `null`. -/
def optStrJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

theorem optStrJson_none : optStrJson none = Json.null := rfl
theorem optStrJson_some (s : String) : optStrJson (some s) = Json.str s := rfl

/-- Whether an optional observed field changed between two observations.
Fails closed: if either side is `none` (unobserved), returns `false`. -/
def changedField (prev curr : Option String) : Bool :=
  match prev, curr with
  | some a, some b => a != b
  | _, _ => false

theorem changedField_none_left (curr : Option String) : changedField none curr = false := rfl

theorem changedField_none_right (prev : Option String) : changedField prev none = false := by
  cases prev <;> rfl

theorem changedField_same (s : String) : changedField (some s) (some s) = false := by
  simp [changedField]

theorem changedField_diff {a b : String} (h : a ≠ b) : changedField (some a) (some b) = true := by
  simp [changedField, h]

theorem changedField_symm (a b : Option String) : changedField a b = changedField b a := by
  cases a <;> cases b <;> simp [changedField, bne_comm]

/-- **Did the cause change between `prev` and `curr`?**
True iff `blockKind` changed, OR `mainSha` was observed in both and changed,
OR `binarySha` was observed in both and changed. -/
def causeChanged (prev curr : Obs) : Bool :=
  (prev.blockKind != curr.blockKind) ||
  changedField prev.mainSha curr.mainSha ||
  changedField prev.binarySha curr.binarySha

theorem changedField_refl (x : Option String) : changedField x x = false := by
  cases x <;> simp [changedField]

theorem causeChanged_refl (o : Obs) : causeChanged o o = false := by
  simp [causeChanged, changedField_refl]

theorem causeChanged_symm (a b : Obs) : causeChanged a b = causeChanged b a := by
  simp only [causeChanged, bne_comm, changedField_symm]

theorem causeChanged_kind {a b : Obs} (h : a.blockKind ≠ b.blockKind) : causeChanged a b = true := by
  simp [causeChanged, h]

theorem causeChanged_mainSha {a b : Obs} {m1 m2 : String}
    (h1 : a.mainSha = some m1) (h2 : b.mainSha = some m2) (hne : m1 ≠ m2) :
    causeChanged a b = true := by
  simp [causeChanged, h1, h2, changedField_diff hne]

theorem causeChanged_binarySha {a b : Obs} {b1 b2 : String}
    (h1 : a.binarySha = some b1) (h2 : b.binarySha = some b2) (hne : b1 ≠ b2) :
    causeChanged a b = true := by
  simp [causeChanged, h1, h2, changedField_diff hne]

theorem causeChanged_unchanged {a b : Obs}
    (hk : a.blockKind = b.blockKind)
    (hm : changedField a.mainSha b.mainSha = false)
    (hb : changedField a.binarySha b.binarySha = false) :
    causeChanged a b = false := by
  simp [causeChanged, hk, hm, hb]

/-! ## Requeue decision -/

/-- What to do with a retryable block when `cause_change` is active. -/
inductive RequeueAction where
  | resubmit
  | leaveUnchanged
  deriving DecidableEq, Repr

/-- Resubmit if there is no prior block of this kind (`none`), or if `causeChanged prev curr`.
Otherwise leave for a person (`leaveUnchanged`). -/
def requeueDecision (prev : Option Obs) (curr : Obs) : RequeueAction :=
  match prev with
  | none => .resubmit
  | some p => if causeChanged p curr then .resubmit else .leaveUnchanged

theorem requeue_first_resubmits (curr : Obs) :
    requeueDecision none curr = .resubmit := rfl

theorem requeue_changed_resubmits {p curr : Obs} (h : causeChanged p curr = true) :
    requeueDecision (some p) curr = .resubmit := by
  simp [requeueDecision, h]

theorem requeue_unchanged_leaves {p curr : Obs} (h : causeChanged p curr = false) :
    requeueDecision (some p) curr = .leaveUnchanged := by
  simp [requeueDecision, h]

/-- **Fail closed on unobserved SHAs**: if `p` and `curr` share the same `blockKind` and `curr`
has neither `mainSha` nor `binarySha` observed, `requeueDecision` does not resubmit. -/
theorem requeue_unobserved_fails_closed {p curr : Obs}
    (hk : p.blockKind = curr.blockKind)
    (hm : curr.mainSha = none) (hb : curr.binarySha = none) :
    requeueDecision (some p) curr = .leaveUnchanged := by
  apply requeue_unchanged_leaves
  exact causeChanged_unchanged hk (by rw [hm]; exact changedField_none_right _) (by rw [hb]; exact changedField_none_right _)

/-! ## Feeding circuit decision -/

/-- One recent outcome entry for the feeding circuit (newest first). -/
inductive Entry where
  | landed
  | blocked (obs : Obs)
  deriving DecidableEq, Repr

/-- Whether the steward keeps feeding or halts for a repeated unchanged block kind. -/
inductive CircuitAction where
  | feed
  | halt (kind : String)
  deriving DecidableEq, Repr

/-- **The feeding circuit with cause-change**: halt with `curr.blockKind` iff the newest two
entries are both `.blocked` with the same `blockKind` AND `causeChanged prev curr = false`.
A `.landed` entry at the head or a changed cause keeps feeding (`.feed`). -/
def circuitDecision : List Entry → CircuitAction
  | .blocked curr :: .blocked prev :: _ =>
    if curr.blockKind == prev.blockKind && !causeChanged prev curr then
      .halt curr.blockKind
    else
      .feed
  | _ => .feed

theorem circuit_landing_resets (rest : List Entry) :
    circuitDecision (.landed :: rest) = .feed := rfl

theorem circuit_short (recent : List Entry) (h : recent.length < 2) :
    circuitDecision recent = .feed := by
  match recent, h with
  | [], _ => rfl
  | [e], _ => cases e <;> rfl
  | _ :: _ :: _, h => simp only [List.length_cons] at h; omega

theorem circuit_halt_iff (curr prev : Obs) (rest : List Entry) :
    circuitDecision (.blocked curr :: .blocked prev :: rest) = .halt curr.blockKind ↔
      curr.blockKind = prev.blockKind ∧ causeChanged prev curr = false := by
  unfold circuitDecision
  by_cases hk : curr.blockKind = prev.blockKind
  · by_cases hc : causeChanged prev curr = false
    · simp [hk, hc]
    · simp [hk, hc]
  · simp [hk]

theorem circuit_changed_feeds {curr prev : Obs} (rest : List Entry) (h : causeChanged prev curr = true) :
    circuitDecision (.blocked curr :: .blocked prev :: rest) = .feed := by
  simp [circuitDecision, h]

theorem circuit_different_kinds {curr prev : Obs} (rest : List Entry) (h : curr.blockKind ≠ prev.blockKind) :
    circuitDecision (.blocked curr :: .blocked prev :: rest) = .feed := by
  simp [circuitDecision, h]

/-! ## JSON wire and fail-closed decoder -/

def Obs.toJson (o : Obs) : Json :=
  Json.mkObj
    [("block_kind", Json.str o.blockKind),
     ("main_sha", optStrJson o.mainSha),
     ("binary_sha", optStrJson o.binarySha)]

private def jstrO (j : Json) (k : String) : Option String :=
  (j.getObjVal? k).toOption.bind (·.getStr?.toOption)

private def optStrDecode (j : Json) (k : String) : Option (Option String) :=
  match j.getObjVal? k with
  | .error _ => some none
  | .ok .null => some none
  | .ok (.str s) => some (some s)
  | .ok _ => none

/-- **Fail-closed decoder** for `Obs`: `block_kind` must be a string; `main_sha` and `binary_sha`
may be absent or `null` (`none`) or a string (`some s`); any other type is refused (`none`). -/
def Obs.ofJson (j : Json) : Option Obs := do
  let kind ← jstrO j "block_kind"
  let m ← optStrDecode j "main_sha"
  let b ← optStrDecode j "binary_sha"
  pure ⟨kind, m, b⟩

theorem Obs.ofJson_null : Obs.ofJson .null = none := rfl

theorem Obs.ofJson_missing_kind (j : Json) (h : jstrO j "block_kind" = none) :
    Obs.ofJson j = none := by
  simp [Obs.ofJson, h]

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

private theorem Obs.get (o : Obs) {k : String} {v : Json}
    (hm : (k, v) ∈ [("block_kind", Json.str o.blockKind), ("main_sha", optStrJson o.mainSha), ("binary_sha", optStrJson o.binarySha)]) :
    o.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat _ ["block_kind", "main_sha", "binary_sha"] rfl (by decide) hm

/-- **Round trip**: every `Obs` encodes and decodes back identically. -/
theorem Obs.ofJson_toJson (o : Obs) : Obs.ofJson o.toJson = some o := by
  have hk := o.get (k := "block_kind") (v := Json.str o.blockKind) (by simp)
  have hm := o.get (k := "main_sha") (v := optStrJson o.mainSha) (by simp)
  have hb := o.get (k := "binary_sha") (v := optStrJson o.binarySha) (by simp)
  have h1 : jstrO o.toJson "block_kind" = some o.blockKind := by
    simp [jstrO, hk, Json.getStr?, Except.toOption, pure, Except.pure]
  have h2 : optStrDecode o.toJson "main_sha" = some o.mainSha := by
    cases hms : o.mainSha <;> simp [hms, optStrJson] at hm <;> simp [optStrDecode, hm]
  have h3 : optStrDecode o.toJson "binary_sha" = some o.binarySha := by
    cases hbs : o.binarySha <;> simp [hbs, optStrJson] at hb <;> simp [optStrDecode, hb]
  simp [Obs.ofJson, h1, h2, h3]

/-! ## Audit record -/

def RequeueAction.name : RequeueAction → String
  | .resubmit => "resubmit"
  | .leaveUnchanged => "leave_unchanged"

def CircuitAction.name : CircuitAction → String
  | .feed => "feed"
  | .halt k => s!"halt:{k}"

/-- One typed cause-change audit record. -/
structure Record where
  prev : Option Obs
  curr : Obs
  changed : Bool
  requeue : RequeueAction
  circuit : CircuitAction
  deriving DecidableEq, Repr

def recordOf (prev : Option Obs) (curr : Obs) : Record :=
  let changed := match prev with | some p => causeChanged p curr | none => true
  let req := requeueDecision prev curr
  let circ := match prev with
    | some p => circuitDecision [.blocked curr, .blocked p]
    | none => .feed
  { prev, curr, changed, requeue := req, circuit := circ }

def Record.toJson (r : Record) : Json :=
  Json.mkObj [("cause_change", Json.mkObj
    [("prev", match r.prev with | some p => p.toJson | none => Json.null),
     ("curr", r.curr.toJson),
     ("changed", Json.bool r.changed),
     ("requeue", Json.str r.requeue.name),
     ("circuit", Json.str r.circuit.name)])]

/-! ## The default-off switch (`cause_change`) -/

/-- Profile key `cause_change`: default OFF (`false`); `true` only for JSON `true` or `1`. -/
def profileSwitch (prof : Json) : Bool :=
  match (prof.getObjVal? "cause_change").toOption with
  | some (.bool b) => b
  | some (.num n) => n == 1
  | _ => false

/-- Env switch `LUNG_CAUSE_CHANGE=1`: default OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

theorem profileSwitch_empty : profileSwitch (Json.mkObj []) = false := rfl
theorem enabledOf_none : enabledOf none = false := rfl

/-! ## Non-vacuity witnesses -/

def obsA : Obs := ⟨"runFailed", some "aaa111", some "bin111"⟩
def obsB : Obs := ⟨"runFailed", some "bbb222", some "bin111"⟩
def obsC : Obs := ⟨"runFailed", some "aaa111", some "bin222"⟩
def obsOther : Obs := ⟨"noAccess", some "aaa111", some "bin111"⟩
def obsUnobs : Obs := ⟨"runFailed", none, none⟩

example : causeChanged obsA obsA = false := by decide +kernel
example : causeChanged obsA obsB = true := by decide +kernel
example : causeChanged obsA obsC = true := by decide +kernel
example : causeChanged obsA obsOther = true := by decide +kernel
example : causeChanged obsA obsUnobs = false := by decide +kernel

example : requeueDecision none obsA = .resubmit := by decide +kernel
example : requeueDecision (some obsA) obsB = .resubmit := by decide +kernel
example : requeueDecision (some obsA) obsC = .resubmit := by decide +kernel
example : requeueDecision (some obsA) obsA = .leaveUnchanged := by decide +kernel
example : requeueDecision (some obsA) obsUnobs = .leaveUnchanged := by decide +kernel

example : circuitDecision [.blocked obsA, .blocked obsA] = .halt "runFailed" := by decide +kernel
example : circuitDecision [.blocked obsB, .blocked obsA] = .feed := by decide +kernel
example : circuitDecision [.blocked obsC, .blocked obsA] = .feed := by decide +kernel
example : circuitDecision [.blocked obsOther, .blocked obsA] = .feed := by decide +kernel
example : circuitDecision [.landed, .blocked obsA, .blocked obsA] = .feed := by decide +kernel
example : circuitDecision [.blocked obsA] = .feed := by decide +kernel

example : Obs.ofJson (Obs.toJson obsA) = some obsA := Obs.ofJson_toJson obsA
example : Obs.ofJson (Obs.toJson obsUnobs) = some obsUnobs := Obs.ofJson_toJson obsUnobs
example : Obs.ofJson (Json.mkObj [("main_sha", Json.str "aaa")]) = none := by decide +kernel
example : profileSwitch (Json.mkObj [("cause_change", Json.bool true)]) = true := by decide +kernel
example : profileSwitch (Json.mkObj [("cause_change", Json.bool false)]) = false := by decide +kernel
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide +kernel

end CauseChange
end LungSpec
