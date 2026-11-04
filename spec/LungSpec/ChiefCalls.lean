import LungSpec.CallGuard
import LungSpec.Chief
/-! # The chief's verbs as the model calls them (decision 0007: the table and the parse leave the handler)

`Chief.call` (`impl/Lung/Chief.lean`) turned a tool name and a JSON object into an act: it kept the verb list in two places (the tool schema the model
reads, and a `match` on names), guarded the call by name patterns, read numbers and texts out of the JSON, and built the `LungSpec.Chief.Verb` the
machine decides on. Here there is **one table** (`table`: name, description, arguments, required, read-only), the guard is `LungSpec.CallGuard.guard` over
it, and the call is parsed to a typed `Call`. The handler builds the model's tool list from the same table, reads the JSON into `Args`, applies `parse`,
performs the world's part and renders the words.

* **The schema is the parser** (`names_eq`, `build_isSome_iff`): the verbs the parser builds are exactly the verbs of the table, so the tool list the model reads
  and the calls the chief accepts cannot drift (a verb added to one and not the other does not compile).
* **A verb about one ask is refused without `issue`** (`parse_needs_issue`) and the parse then holds a number (`parse_issue`): the chief's every verb but the two
  listings names an ask.
* **The verb the machine gets is the call, no more** (`Call.verb`; `take_complete`, `steer_given`, `ask_given`, `close_landed`): an ask is "complete" when the ledger
  has it and its Intent and Done when are not empty; a message or a question is given when it is not empty; the landing the machine is told is the
  handler's evidence (`LungSpec.Chief.close_needs_landed` is about it).

What is **not** proved: that a description is true; the evidence itself. `impl/Lung/ChiefCallsCheck.lean` pins the table against the tool list the handler built
before, and the guard against the refusals it gave. One behaviour changes: a name that is not a verb but ends like one (`foo_ask`) was refused for lacking
`issue`; it is refused as an unknown verb now. -/
namespace LungSpec.ChiefCalls
open LungSpec CallGuard

/-- The chief's verbs: what the model is shown, and what the guard checks. -/
def table : List VerbSpec := [
  { name := "list_asks", desc := "List the open asks in the ledger, and which are already in your record.", readOnly := true },
  { name := "take_ask", desc := "Copy an ask into your own record (the queue). Refused if the ask lacks an Intent or a Done when: never guessed.",
    props := [("issue", "Ask number")], required := ["issue"] },
  { name := "start_steward", desc := "Hand a taken ask to a steward (a separate agent one level down). Its report arrives as a message.",
    props := [("issue", "Ask number")], required := ["issue"] },
  { name := "verify_ask",
    desc := "Have a validator, who is not the steward, judge whether the ask's Done when is met. Only its PASS lets you close the ask. If the work is delivered on a branch and not yet landed, pass that branch as `ref` (the steward's report names it, e.g. agent/1-t1): the validator then judges that ref, not main.",
    props := [("issue", "Ask number"), ("ref", "The branch holding the delivered work, from the steward's report; omit once it has landed on main"),
              ("pr", "The pull request URL delivering it, from the steward's report; the ask closes only once it is MERGED")],
    required := ["issue"] },
  { name := "steer_steward", desc := "Send a running steward a message it will read at its next turn boundary (a durable inbox item, not an interruption).",
    props := [("issue", "Ask number"), ("message", "What it should do or change")], required := ["issue", "message"] },
  { name := "ask_principal", desc := "Hold an ask for a decision only the principal can make. State it so it stands alone: lead with the evidence, give options and a recommendation.",
    props := [("issue", "Ask number"), ("question", "The decision needed"), ("options", "The options"), ("recommendation", "What you recommend")],
    required := ["issue", "question"] },
  { name := "close_ask", desc := "Close a verified ask and note it on the ledger. Refused unless a validator passed it.",
    props := [("issue", "Ask number")], required := ["issue"] },
  { name := "list_items", desc := "List everything in your record with its stage.", readOnly := true },
  { name := "read_item", desc := "Show one item: intent, done-when, verdict, the steward's report and any held decision.",
    props := [("issue", "Ask number")], required := ["issue"], readOnly := true }]

/-- The argument that names the ask. -/
def subject : String := "issue"

/-- A call the chief understood. -/
inductive Call
  | listAsks
  | take (n : Nat)
  | startSteward (n : Nat)
  | verify (n : Nat) (ref pr : String)
  | steer (n : Nat) (message : String)
  | askPrincipal (n : Nat) (question options recommendation : String)
  | close (n : Nat)
  | listItems
  | read (n : Nat)

/-- The call a name and its arguments make, for the names of the table (`none` for any other). The ask number is read as `0` when absent: the guard has
already refused a verb that needs it. -/
def build (name : String) (a : Args) : Option Call :=
  let n := (natOf (a subject)).getD 0
  if name == "list_asks" then some .listAsks
  else if name == "take_ask" then some (.take n)
  else if name == "start_steward" then some (.startSteward n)
  else if name == "verify_ask" then some (.verify n (strOf (a "ref")) (strOf (a "pr")))
  else if name == "steer_steward" then some (.steer n (strOf (a "message")))
  else if name == "ask_principal" then some (.askPrincipal n (strOf (a "question")) (strOf (a "options")) (strOf (a "recommendation")))
  else if name == "close_ask" then some (.close n)
  else if name == "list_items" then some .listItems
  else if name == "read_item" then some (.read n)
  else none

/-- **What a tool call means**: refused by the guard, or the typed call. -/
def parse (name : String) (args : Option Args) (times : Nat) : Except Refused Call :=
  match guard table subject name args times with
  | some r => .error r
  | none =>
    match args, build name (args.getD fun _ => .missing) with
    | some _, some c => .ok c
    | _, _ => .error (.unknown name)

def names : List String := table.map (·.name)

/-- The table's names are the verbs the parser builds, and no others. -/
theorem build_isSome_iff (name : String) (a : Args) : (build name a).isSome = true ↔ name ∈ names := by
  simp only [build, names, table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  repeat' split
  all_goals simp_all

/-- The ask a call is about, when it is about one. -/
def Call.issue : Call → Option Nat
  | .listAsks | .listItems => none
  | .take n | .startSteward n | .verify n _ _ | .steer n _ | .askPrincipal n _ _ _ | .close n | .read n => some n

/-- Does the verb of this name act on an ask? -/
def hasIssue (name : String) : Bool :=
  match build name (fun _ => .missing) with
  | some c => c.issue.isSome
  | none => false

/-- **The schema says which verbs need an ask**: every verb that acts on one has `issue` among its required arguments. -/
theorem issue_verbs_required : ∀ v ∈ table, hasIssue v.name = true → v.required.contains subject = true := by
  intro v hv h
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [hasIssue, build, Call.issue, subject]

theorem build_issue_indep (name : String) (a b : Args) :
    (build name a).map (fun c => c.issue.isSome) = (build name b).map (fun c => c.issue.isSome) := by
  simp only [build]
  repeat' split
  all_goals simp_all [Call.issue]

/-- **A call that acts on an ask holds the number the model gave**: the guard has refused the call otherwise, and the number is read, never defaulted. -/
theorem parse_ok_issue (name : String) (a : Args) (times : Nat) (c : Call) (h : parse name (some a) times = .ok c) (n : Nat) (hn : c.issue = some n) :
    natOf (a subject) = some n := by
  unfold parse at h
  cases hg : guard table subject name (some a) times with
  | some r => simp [hg] at h
  | none =>
    simp only [hg] at h
    have hb : build name a = some c := by
      cases hb : build name a <;> simp_all
    have hhas : hasIssue name = true := by
      have := build_issue_indep name a (fun _ => .missing)
      simp only [hasIssue]
      rw [hb] at this
      cases hb2 : build name (fun _ => .missing) with
      | none => simp [hb2] at this
      | some c2 => simp only [hb2, Option.map_some, Option.some.injEq] at this ⊢; rw [← this]; simp [hn]
    cases hl : lookup table name with
    | none => simp [CallGuard.guard, hl] at hg
    | some v =>
      have hv : v.name = name := by
        have := List.find?_some hl
        simpa [lookup] using this
      have hmem : v ∈ table := List.mem_of_find?_eq_some hl
      have hreq := issue_verbs_required v hmem (by rw [hv]; exact hhas)
      simp only [CallGuard.guard, hl, hreq] at hg
      have hsome : (natOf (a subject)).isSome = true := by
        cases hn2 : natOf (a subject) with
        | some _ => rfl
        | none => exfalso; cases hr : v.readOnly <;> simp [hr, hn2] at hg <;> split at hg <;> simp at hg
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [hm]
      simp only [build, hm] at hb
      repeat' split at hb
      all_goals first
        | (simp at hb; done)
        | (injection hb with hb; subst hb; simp [Call.issue] at hn; try simp [hn])

/-- **A name that is no verb is refused as unknown.** -/
theorem parse_unknown (name : String) (a : Args) (times : Nat) (h : name ∉ names) : ∃ r, parse name (some a) times = .error r ∧ r.text = Refusal.unknownVerb name := by
  have hl : lookup table name = none := by
    simp only [lookup, List.find?_eq_none, names, List.mem_map] at h ⊢
    intro v hv hb
    exact h ⟨v, hv, by simpa using hb⟩
  exact ⟨.unknown name, by simp [parse, guard_unknown table subject name a times hl], rfl⟩

/-- **A verb about an ask is refused without `issue`** (when it is not a read-only call being repeated). -/
theorem parse_needs_issue (name : String) (a : Args) (times : Nat) (v : VerbSpec) (hv : lookup table name = some v)
    (hreq : v.required.contains subject = true) (hmiss : natOf (a subject) = none) (hnr : ¬ (v.readOnly = true ∧ doomLimit ≤ times)) :
    ∃ r, parse name (some a) times = .error r ∧ r.text = Refusal.needsArg name subject := by
  exact ⟨.needsArg name subject, by simp [parse, guard_needs_subject table subject name a times v hv hreq hmiss hnr], rfl⟩

/-! ### The verb the machine is given -/

/-- What the handler read from the world for the verb: the ledger's open ask (its Intent and Done when), and the evidence that work landed. -/
structure World where
  ask    : Option (String × String)
  landed : Bool

/-- The verb of `LungSpec.Chief` a call stands for. -/
def Call.verb (w : World) : Call → Chief.Verb
  | .take n => .take n w.ask.isSome ((w.ask.map (·.1)).getD "" != "") ((w.ask.map (·.2)).getD "" != "")
  | .startSteward n => .startSteward n
  | .steer n m => .steer n (m != "")
  | .verify n _ _ => .verify n
  | .askPrincipal n q _ _ => .askPrincipal n (q != "")
  | .close n => .close n w.landed
  | .listAsks | .listItems => .list
  | .read n => .read n

/-- **An ask is taken only when the ledger has it with an Intent and a Done when that are not empty.** -/
theorem take_needs_text (st : Chief.State) (n : Nat) (w : World) (v : Chief.Verb) (hv : (Call.take n).verb w = v)
    (hr : (Chief.verb st v).reply = .taken n) : ∃ i d, w.ask = some (i, d) ∧ i ≠ "" ∧ d ≠ "" := by
  simp only [Call.verb] at hv
  subst hv
  cases hv : Chief.verb st (.take n w.ask.isSome ((w.ask.map (·.1)).getD "" != "") ((w.ask.map (·.2)).getD "" != "")) with
  | mk st' reply acts =>
    rw [hv] at hr
    have hr' : reply = .taken n := hr
    have h := Chief.take_needs_complete_ask st n _ _ _ st' acts (by rw [hv, hr'])
    obtain ⟨hi, hd⟩ := h
    cases hw : w.ask with
    | none => simp [hw] at hi
    | some p => exact ⟨p.1, p.2, rfl, by simpa [hw] using hi, by simpa [hw] using hd⟩

/-- **A steer is queued only with a message, a decision is held only with a question.** -/
theorem steer_needs_message (st : Chief.State) (n : Nat) (m : String) (w : World) (v : Chief.Verb) (hv : (Call.steer n m).verb w = v)
    (hr : (Chief.verb st v).reply = .steerQueued n) : m ≠ "" := by
  simp only [Call.verb] at hv
  subst hv
  intro hm
  simp [Chief.verb, hm] at hr
  split at hr <;> simp_all

theorem hold_needs_question (st : Chief.State) (n k : Nat) (q o r : String) (w : World) (v : Chief.Verb) (hv : (Call.askPrincipal n q o r).verb w = v)
    (hr : (Chief.verb st v).reply = .held n k) : q ≠ "" := by
  simp only [Call.verb] at hv
  subst hv
  intro hq
  simp [Chief.verb, hq] at hr
  split at hr <;> simp_all

/-- **A close is told only what the handler's evidence says**, and the machine closes an ask only on proof it landed (`Chief.close_needs_landed`). -/
theorem close_uses_evidence (n : Nat) (w : World) : (Call.close n).verb w = .close n w.landed := rfl

end LungSpec.ChiefCalls
