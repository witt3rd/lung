import Lean.Data.Json
/-! # LungSpec.Charter: a project's mutable goals, budget and autonomy as data, with history (decisions 0053, 0055), **unwired**

The owner's rule (0055): budgets and goals are per-project DATA, set by the owner and mutable at any time, never fixed in code and never a default of ours. This module states the record
(`Charter`), its decoder from JSON (`decode`, with typed refusals that name the key), its append-only history (`append`, `current`), the one rule no data can override (`needsOwner`: the
escalation rule of AGENTS.md) and the spend window the dispatcher's breaker reads (`spentInWindow`, `mayFeed`). Nothing imports it; no `impl/` uses it.

* `decode`: `project` and `repoUrl` are required non-empty strings, `version` a natural number; `steward` (a string or null), `budget` (`amountPico`, `windowSeconds`), `goals` (`id`, `text`, `priority`, `active`) and
  `autonomy` (`alone`: action names) may be absent: absent means no steward, no budget (a steward may not feed), no goals, and nothing done alone. A goal id may appear once.
* `append`: the first entry has version 1, each later one the last version plus one, and every entry names the history's project; anything else is a typed refusal (`stale`, `foreign`).
* `needsOwner`: true unless the action is in `autonomy.alone` and is not one of the always-ask actions (`deleteData`, `touchSecrets`, `actOutsideProject`, `editCharter`, `editDecisions`).
* `mayFeed`: fails closed: no budget, no feeding; with a budget, the spend of this project in the half-open window `(now - windowSeconds, now]` must be below the amount.

Proved, each beside a non-vacuity witness: `decode_refuses_missing_project`, `decode_refuses_wrong_type`, `decode_refuses_empty_repo`, `decode_refuses_duplicate_goal`, `append_monotone`, `append_refuses_stale`,
`append_refuses_foreign`, `current_is_last`, `history_append_only`, `needsOwner_always_ask`, `needsOwner_alone`, `mayFeed_closed_without_budget`, `mayFeed_under_budget`, `mayFeed_at_budget`,
`spentInWindow_ignores_other_projects` and `spentInWindow_window`.

Not proved: that the keys read are the ones a given writer emits, nor anything about how a number is printed. -/
namespace LungSpec.Charter
open Lean

/-- A spend ceiling: pico-dollars per rolling window of seconds. Both are data. -/
structure Budget where
  /-- The most that may be spent in one window, in pico-dollars. -/
  amountPico : Nat
  /-- The window's length in seconds. -/
  windowSeconds : Nat
  deriving DecidableEq, Repr

/-- One goal of a project. -/
structure Goal where
  /-- Its id, unique within a charter. -/
  id : String
  /-- What it says, carried and never read by code. -/
  text : String
  /-- Its priority. -/
  priority : Nat
  /-- Whether it is being pursued now. -/
  active : Bool
  deriving DecidableEq, Repr

/-- The typed kinds of act a steward may attempt. -/
inductive Action where
  | landInProject
  | spend
  | deleteData
  | touchSecrets
  | actOutsideProject
  | editCharter
  | editDecisions
  deriving DecidableEq, Repr

/-- What the owner lets the steward do without asking. -/
structure Autonomy where
  /-- The actions done alone (data; `needsOwner` still asks for the always-ask ones). -/
  alone : List Action
  deriving DecidableEq, Repr

/-- A project's charter. -/
structure Charter where
  /-- The project's id. -/
  project : String
  /-- Its repository URL. -/
  repoUrl : String
  /-- The identity of its steward, if any. -/
  steward : Option String
  /-- Its spend envelope, if any. -/
  budget : Option Budget
  /-- Its goals. -/
  goals : List Goal
  /-- Its autonomy limits. -/
  autonomy : Autonomy
  /-- Its version in the history. -/
  version : Nat
  deriving DecidableEq, Repr

/-- Why a decoding or an append was refused. -/
inductive Refusal where
  /-- A required key is absent. -/
  | missing (key : String)
  /-- A key holds a value of the wrong type. -/
  | wrongType (key : String)
  /-- A key that must not be empty is. -/
  | empty (key : String)
  /-- A goal id appears twice. -/
  | duplicateGoal (id : String)
  /-- The entry's version is not the one after the last (expected, got). -/
  | stale (expected got : Nat)
  /-- The entry is for another project than the history's (history's, entry's). -/
  | foreign (expected got : String)
  deriving DecidableEq, Repr

/-- Equality of results, for the witnesses. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Decoding -/

/-- A required string. -/
def reqStr (pre : String) (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.str s) => .ok s
  | .ok _ => .error (.wrongType (pre ++ k))

/-- A required natural number. -/
def reqNat (pre : String) (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType (pre ++ k))

/-- A required boolean. -/
def reqBool (pre : String) (j : Json) (k : String) : Except Refusal Bool :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.bool b) => .ok b
  | .ok _ => .error (.wrongType (pre ++ k))

/-- An optional string: absent or null is none. -/
def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.wrongType k)

/-- The action a name stands for. -/
def actionOfName : String → Option Action
  | "landInProject" => some .landInProject
  | "spend" => some .spend
  | "deleteData" => some .deleteData
  | "touchSecrets" => some .touchSecrets
  | "actOutsideProject" => some .actOutsideProject
  | "editCharter" => some .editCharter
  | "editDecisions" => some .editDecisions
  | _ => none

/-- A list of action names. -/
def actionsOfList : List Json → Except Refusal (List Action)
  | [] => .ok []
  | .str s :: r =>
    match actionOfName s with
    | none => .error (.wrongType "autonomy.alone")
    | some a => match actionsOfList r with
      | .error e => .error e
      | .ok l => .ok (a :: l)
  | _ :: _ => .error (.wrongType "autonomy.alone")

/-- The autonomy: absent means nothing alone. -/
def autonomyOf (j : Json) : Except Refusal Autonomy :=
  match j.getObjVal? "autonomy" with
  | .error _ => .ok ⟨[]⟩
  | .ok a => match a.getObjVal? "alone" with
    | .error _ => .ok ⟨[]⟩
    | .ok (.arr xs) => match actionsOfList xs.toList with
      | .error e => .error e
      | .ok l => .ok ⟨l⟩
    | .ok _ => .error (.wrongType "autonomy.alone")

/-- One goal. -/
def goalOf (g : Json) : Except Refusal Goal :=
  match reqStr "goals." g "id" with
  | .error e => .error e
  | .ok i => match reqStr "goals." g "text" with
    | .error e => .error e
    | .ok t => match reqNat "goals." g "priority" with
      | .error e => .error e
      | .ok p => match reqBool "goals." g "active" with
        | .error e => .error e
        | .ok a => .ok ⟨i, t, p, a⟩

/-- A list of goals. -/
def goalsOfList : List Json → Except Refusal (List Goal)
  | [] => .ok []
  | g :: r => match goalOf g with
    | .error e => .error e
    | .ok x => match goalsOfList r with
      | .error e => .error e
      | .ok l => .ok (x :: l)

/-- The goals: absent means none. -/
def goalsOf (j : Json) : Except Refusal (List Goal) :=
  match j.getObjVal? "goals" with
  | .error _ => .ok []
  | .ok (.arr xs) => goalsOfList xs.toList
  | .ok _ => .error (.wrongType "goals")

/-- The budget: absent or null means none. -/
def budgetOf (j : Json) : Except Refusal (Option Budget) :=
  match j.getObjVal? "budget" with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok b => match reqNat "budget." b "amountPico" with
    | .error e => .error e
    | .ok a => match reqNat "budget." b "windowSeconds" with
      | .error e => .error e
      | .ok w => .ok (some ⟨a, w⟩)

/-- The first id that appears again later in the list, if any. -/
def firstDup : List String → Option String
  | [] => none
  | x :: xs => if x ∈ xs then some x else firstDup xs

/-- The syntactic phase: every key read and typed, the two required strings non-empty. -/
def parse (j : Json) : Except Refusal Charter :=
  match reqStr "" j "project" with
  | .error e => .error e
  | .ok p =>
    if p = "" then .error (.empty "project") else
    match reqStr "" j "repoUrl" with
    | .error e => .error e
    | .ok u =>
      if u = "" then .error (.empty "repoUrl") else
      match reqNat "" j "version" with
      | .error e => .error e
      | .ok v => match optStr j "steward" with
        | .error e => .error e
        | .ok s => match budgetOf j with
          | .error e => .error e
          | .ok b => match goalsOf j with
            | .error e => .error e
            | .ok gs => match autonomyOf j with
              | .error e => .error e
              | .ok a => .ok ⟨p, u, s, b, gs, a, v⟩

/-- A charter from JSON, or the typed refusal naming the key. -/
def decode (j : Json) : Except Refusal Charter :=
  match parse j with
  | .error e => .error e
  | .ok c => match firstDup (c.goals.map (·.id)) with
    | some d => .error (.duplicateGoal d)
    | none => .ok c

/-- A missing project is refused, naming `project`. -/
theorem decode_refuses_missing_project (j : Json) (e : String) (h : j.getObjVal? "project" = .error e) :
    decode j = .error (.missing "project") := by
  simp [decode, parse, reqStr, h]

/-- A project that is not a string is refused. -/
theorem decode_refuses_wrong_type (j v : Json) (h : j.getObjVal? "project" = .ok v) (hv : ∀ s, v ≠ .str s) :
    decode j = .error (.wrongType "project") := by
  cases v <;> simp_all [decode, parse, reqStr]

/-- An empty repository URL is refused (the project being fine). -/
theorem decode_refuses_empty_repo (j : Json) (p : String) (hp : j.getObjVal? "project" = .ok (.str p)) (hne : p ≠ "")
    (hu : j.getObjVal? "repoUrl" = .ok (.str "")) : decode j = .error (.empty "repoUrl") := by
  simp [decode, parse, reqStr, hp, hu, hne]

/-- A repeated goal id is refused when the rest parses. -/
theorem decode_refuses_duplicate_goal (j : Json) (c : Charter) (d : String) (hp : parse j = .ok c)
    (hd : firstDup (c.goals.map (·.id)) = some d) : decode j = .error (.duplicateGoal d) := by
  simp [decode, hp, hd]

/-- A well-formed charter object, for witnesses. -/
def sample : Json :=
  Json.mkObj [("project", "p"), ("repoUrl", "u"), ("version", 1)]

/-- A goal object, for witnesses. -/
def goalJ (i : String) : Json :=
  Json.mkObj [("id", i), ("text", "t"), ("priority", 1), ("active", true)]

example : (sample.getObjVal? "project").toOption.isSome = true := by decide +kernel
example : decode (Json.mkObj []) = .error (.missing "project") := by decide +kernel
example : decode (Json.mkObj [("project", 3)]) = .error (.wrongType "project") := by decide +kernel
example : decode (Json.mkObj [("project", "p"), ("repoUrl", "")]) = .error (.empty "repoUrl") := by decide +kernel
example : decode sample = .ok ⟨"p", "u", none, none, [], ⟨[]⟩, 1⟩ := by decide +kernel
example : decode (Json.mkObj [("project", "p"), ("repoUrl", "u"), ("version", 1),
    ("goals", Json.arr #[goalJ "a", goalJ "b", goalJ "a"])]) = .error (.duplicateGoal "a") := by decide +kernel
example : (decode (Json.mkObj [("project", "p"), ("repoUrl", "u"), ("version", 1),
    ("goals", Json.arr #[goalJ "a", goalJ "b"])])).toOption.map (·.goals.length) = some 2 := by decide +kernel

/-! ## History -/

/-- One recorded charter: who set it, and when. -/
structure Entry where
  /-- The charter as set. -/
  charter : Charter
  /-- When, in seconds. -/
  «at» : Nat
  /-- By whom. -/
  «by» : String
  deriving DecidableEq, Repr

/-- The history of a project's charter, oldest first. -/
abbrev History := List Entry

/-- Append an entry: the project must be the history's and the version the last plus one (1 for the first). -/
def append (h : History) (e : Entry) : Except Refusal History :=
  match h.getLast? with
  | none => if e.charter.version = 1 then .ok (h ++ [e]) else .error (.stale 1 e.charter.version)
  | some l =>
    if l.charter.project ≠ e.charter.project then .error (.foreign l.charter.project e.charter.project)
    else if e.charter.version = l.charter.version + 1 then .ok (h ++ [e])
    else .error (.stale (l.charter.version + 1) e.charter.version)

/-- The charter in force: the last entry's. -/
def current (h : History) : Option Charter := h.getLast?.map (·.charter)

/-- A charter for witnesses. -/
def mk (p : String) (v : Nat) : Charter := ⟨p, "u", none, none, [], ⟨[]⟩, v⟩

/-- An accepted append has a strictly greater version than the last before it (and the first is 1). -/
theorem append_monotone (h h' : History) (e : Entry) (l : Entry) (hl : h.getLast? = some l)
    (ha : append h e = .ok h') : l.charter.version < e.charter.version := by
  simp only [append, hl] at ha
  split at ha
  · contradiction
  · split at ha
    · omega
    · contradiction

/-- An entry whose version is not the next is refused as stale. -/
theorem append_refuses_stale (h : History) (e l : Entry) (hl : h.getLast? = some l)
    (hp : l.charter.project = e.charter.project) (hv : e.charter.version ≠ l.charter.version + 1) :
    append h e = .error (.stale (l.charter.version + 1) e.charter.version) := by
  simp [append, hl, hp, hv]

/-- An entry for another project is refused as foreign. -/
theorem append_refuses_foreign (h : History) (e l : Entry) (hl : h.getLast? = some l)
    (hp : l.charter.project ≠ e.charter.project) :
    append h e = .error (.foreign l.charter.project e.charter.project) := by
  simp [append, hl, hp]

/-- The charter in force after an entry is that entry's. -/
theorem current_is_last (h : History) (e : Entry) : current (h ++ [e]) = some e.charter := by
  simp [current]

/-- An accepted append leaves every earlier entry as it was: the old history is a prefix of the new. -/
theorem history_append_only (h h' : History) (e : Entry) (ha : append h e = .ok h') :
    h' = h ++ [e] ∧ h <+: h' := by
  have : h' = h ++ [e] := by
    simp only [append] at ha
    split at ha
    · split at ha <;> simp_all
    · split at ha
      · contradiction
      · split at ha <;> simp_all
  exact ⟨this, ⟨[e], this.symm⟩⟩

example : append [] ⟨mk "p" 1, 5, "o"⟩ = .ok [⟨mk "p" 1, 5, "o"⟩] := by decide +kernel
example : append [] ⟨mk "p" 2, 5, "o"⟩ = .error (.stale 1 2) := by decide +kernel
example : append [⟨mk "p" 1, 5, "o"⟩] ⟨mk "p" 2, 6, "o"⟩ = .ok [⟨mk "p" 1, 5, "o"⟩, ⟨mk "p" 2, 6, "o"⟩] := by decide +kernel
example : append [⟨mk "p" 1, 5, "o"⟩] ⟨mk "p" 3, 6, "o"⟩ = .error (.stale 2 3) := by decide +kernel
example : append [⟨mk "p" 1, 5, "o"⟩] ⟨mk "p" 1, 6, "o"⟩ = .error (.stale 2 1) := by decide +kernel
example : append [⟨mk "p" 1, 5, "o"⟩] ⟨mk "q" 2, 6, "o"⟩ = .error (.foreign "p" "q") := by decide +kernel
example : current [⟨mk "p" 1, 5, "o"⟩, ⟨mk "p" 2, 6, "o"⟩] = some (mk "p" 2) := by decide +kernel
example : current [] = none := by decide +kernel
example : (⟨mk "p" 1, 5, "o"⟩ : Entry).charter.version <
    (⟨mk "p" 2, 6, "o"⟩ : Entry).charter.version := by decide +kernel
example : [(⟨mk "p" 1, 5, "o"⟩ : Entry)] <+: [⟨mk "p" 1, 5, "o"⟩, ⟨mk "p" 2, 6, "o"⟩] :=
  ⟨[⟨mk "p" 2, 6, "o"⟩], rfl⟩

/-! ## Autonomy -/

/-- The actions that always go to the owner, whatever a charter says (AGENTS.md "Escalation"). -/
def alwaysAsk : Action → Bool
  | .deleteData => true
  | .touchSecrets => true
  | .actOutsideProject => true
  | .editCharter => true
  | .editDecisions => true
  | _ => false

/-- Whether the owner must be asked: unless the charter lets the steward do it alone and it is not always-ask. -/
def needsOwner (c : Charter) (a : Action) : Bool := alwaysAsk a || !(c.autonomy.alone.contains a)

/-- No data overrides the always-ask actions: for every charter they need the owner. -/
theorem needsOwner_always_ask (c : Charter) (a : Action) (h : alwaysAsk a = true) : needsOwner c a = true := by
  simp [needsOwner, h]

/-- An action the charter lets the steward do alone, and that is not always-ask, does not need the owner. -/
theorem needsOwner_alone (c : Charter) (a : Action) (hin : a ∈ c.autonomy.alone) (hn : alwaysAsk a = false) :
    needsOwner c a = false := by
  simp [needsOwner, hn, hin]

/-- A charter that lists every action as alone. -/
def allAlone : Charter :=
  ⟨"p", "u", none, none, [], ⟨[.landInProject, .spend, .deleteData, .touchSecrets, .actOutsideProject, .editCharter, .editDecisions]⟩, 1⟩

example : alwaysAsk .deleteData = true ∧ alwaysAsk .touchSecrets = true ∧ alwaysAsk .actOutsideProject = true ∧
    alwaysAsk .editCharter = true ∧ alwaysAsk .editDecisions = true := by decide +kernel
example : needsOwner allAlone .deleteData = true ∧ needsOwner allAlone .touchSecrets = true ∧
    needsOwner allAlone .actOutsideProject = true ∧ needsOwner allAlone .editCharter = true ∧
    needsOwner allAlone .editDecisions = true := by decide +kernel
example : needsOwner allAlone .landInProject = false ∧ needsOwner allAlone .spend = false := by decide +kernel
example : needsOwner (mk "p" 1) .landInProject = true := by decide +kernel
example : (Action.landInProject ∈ allAlone.autonomy.alone) ∧ alwaysAsk .landInProject = false := by decide +kernel

/-! ## The budget window -/

/-- One recorded spend. -/
structure Spend where
  /-- When, in seconds. -/
  «at» : Nat
  /-- Which project. -/
  project : String
  /-- How much, in pico-dollars. -/
  pico : Nat
  deriving DecidableEq, Repr

/-- Whether a spend counts: the project's, and in `(now - windowSeconds, now]` (written without subtraction). -/
def counts (p : String) (w now : Nat) (s : Spend) : Bool :=
  s.project == p && decide (now < s.«at» + w) && decide (s.«at» ≤ now)

/-- The sum of the spends that count. -/
def sumCounted (p : String) (w now : Nat) : List Spend → Nat
  | [] => 0
  | s :: r => (if counts p w now s then s.pico else 0) + sumCounted p w now r

/-- The project's spend in the window ending now; 0 when there is no budget. -/
def spentInWindow (c : Charter) (now : Nat) (ss : List Spend) : Nat :=
  match c.budget with
  | none => 0
  | some b => sumCounted c.project b.windowSeconds now ss

/-- May the steward feed work: never without a budget; with one, only while the window's spend is below the amount. -/
def mayFeed (c : Charter) (now : Nat) (ss : List Spend) : Bool :=
  match c.budget with
  | none => false
  | some b => decide (spentInWindow c now ss < b.amountPico)

/-- No budget, no feeding. -/
theorem mayFeed_closed_without_budget (c : Charter) (now : Nat) (ss : List Spend) (h : c.budget = none) :
    mayFeed c now ss = false := by
  simp [mayFeed, h]

/-- Under the amount, feeding is allowed. -/
theorem mayFeed_under_budget (c : Charter) (now : Nat) (ss : List Spend) (b : Budget) (hb : c.budget = some b)
    (hs : spentInWindow c now ss < b.amountPico) : mayFeed c now ss = true := by
  simp [mayFeed, hb, hs]

/-- At the amount (spent = amount), feeding stops. -/
theorem mayFeed_at_budget (c : Charter) (now : Nat) (ss : List Spend) (b : Budget) (hb : c.budget = some b)
    (hs : spentInWindow c now ss = b.amountPico) : mayFeed c now ss = false := by
  simp [mayFeed, hb, hs]

/-- Another project's spend is not counted. -/
theorem spentInWindow_ignores_other_projects (c : Charter) (now : Nat) (s : Spend) (ss : List Spend)
    (h : s.project ≠ c.project) : spentInWindow c now (s :: ss) = spentInWindow c now ss := by
  unfold spentInWindow
  cases c.budget with
  | none => rfl
  | some b => simp [sumCounted, counts, h]

/-- The window is half-open: a spend exactly `windowSeconds` old is outside; one second newer is inside. -/
theorem spentInWindow_window (c : Charter) (now : Nat) (s : Spend) (ss : List Spend) (b : Budget)
    (hb : c.budget = some b) (hp : s.project = c.project) :
    (s.«at» + b.windowSeconds = now → spentInWindow c now (s :: ss) = spentInWindow c now ss) ∧
    (0 < b.windowSeconds → s.«at» + b.windowSeconds = now + 1 →
      spentInWindow c now (s :: ss) = s.pico + spentInWindow c now ss) := by
  constructor
  · intro h
    simp only [spentInWindow, hb, sumCounted, counts, hp]
    have : ¬ now < s.«at» + b.windowSeconds := by omega
    simp [this]
  · intro hw h
    simp only [spentInWindow, hb, sumCounted, counts, hp]
    have h1 : now < s.«at» + b.windowSeconds := by omega
    have h2 : s.«at» ≤ now := by omega
    simp [h1, h2]

/-- A charter with a budget of 100 pico-dollars per 10 seconds. -/
def budgeted : Charter := ⟨"p", "u", none, some ⟨100, 10⟩, [], ⟨[]⟩, 1⟩

example : mayFeed (mk "p" 1) 100 [] = false := by decide +kernel
example : mayFeed budgeted 100 [] = true := by decide +kernel
example : mayFeed budgeted 100 [⟨95, "p", 99⟩] = true := by decide +kernel
example : mayFeed budgeted 100 [⟨95, "p", 100⟩] = false := by decide +kernel
example : mayFeed budgeted 100 [⟨95, "p", 60⟩, ⟨99, "p", 40⟩] = false := by decide +kernel
example : spentInWindow (mk "p" 1) 100 [⟨95, "p", 60⟩] = 0 := by decide +kernel
example : spentInWindow budgeted 100 [⟨95, "q", 60⟩, ⟨96, "p", 7⟩] = 7 := by decide +kernel
example : spentInWindow budgeted 100 [⟨90, "p", 60⟩] = 0 := by decide +kernel
example : spentInWindow budgeted 100 [⟨91, "p", 60⟩] = 60 := by decide +kernel
example : spentInWindow budgeted 100 [⟨100, "p", 60⟩] = 60 := by decide +kernel
example : spentInWindow budgeted 100 [⟨101, "p", 60⟩] = 0 := by decide +kernel

end LungSpec.Charter
