import LungSpec.Refusal
import LungSpec.Records
/-! # What the chief says when a verb worked (decision 0007: the ok wording leaves the handler)

`LungSpec.Refusal.chiefWording` gives the words of a refusal. What a verb that **succeeded** says to the model was still written inside `Chief.call`:
the six confirmations, the hold the principal is asked to decide (the text posted to the ledger), the commission a steward starts from, the ledger note when
an ask closes. They are here, pure and total, as `Seg` lists like the refusals, so the same statements hold of them:

* **A confirmation is a bracketed statement that names its ask** (`ok_bracketed`, `ok_names_ask`), and a hold's names its **key** (`held_names_key`): the
  model is told the number it must use to resolve it, and where.
* **Every reply has a wording** (`ok_partition`): a reply that is a success has a confirmation here (or is a listing, worded by `LungSpec.ChiefShow`); a
  refusal has none here and is `Refusal.chiefWording`'s. So no constructor of a reply falls through both.
* **Advice is legal** (`taken_next_legal`): a confirmation that tells the model "Next: start_steward N" is said only after a take, and in the state the take
  leaves `Chief.verb` accepts `start_steward N` (a record taken is assigned, and a steward that is not running can be started).
* **The hold carries the question verbatim** (`holdText_question`, `holdText_options`, `holdText_recommendation`, `holdText_names_ask`): the principal reads
  what the chief wrote, not a summary of it, and the pull request when there is one (`holdText_pr`). **The commission carries the ask verbatim**
  (`commission_intent`, `commission_done_when`, `commission_title`).

What is **not** proved: that the wording is adequate; that the ledger shows the hold text unchanged (that is the ledger port's contract). The golden test
(`impl/Lung/ChiefSayCheck.lean`) pins every string byte for byte against what `Chief.call` produced before. -/
namespace LungSpec.ChiefSay
open LungSpec
open LungSpec.Refusal (Seg render bracket)

/-- The ask a successful reply is about. -/
def askOf : Chief.Reply → Option Nat
  | .taken n | .started n _ | .steerQueued n | .validating n | .held n _ | .closed n => some n
  | _ => none

/-- The body of a confirmation. `fresh` says whether a steer was newly queued (`false`: the same message was already in the steward's inbox). -/
def okBody (fresh : Bool) : Chief.Reply → Option (List Seg)
  | .taken n => some [.lit "#", .num n, .lit " taken into the record (assigned). Next: start_steward ", .num n, .lit "."]
  | .started n sid => some [.lit "steward #", .num sid, .lit " started for #", .num n, .lit " (one level down). Its report arrives as a message."]
  | .steerQueued n =>
    some [.lit "steer queued for #", .num n, .lit "'s steward", .lit (if fresh then "" else " (already queued)"), .lit "; it reads it at its next turn boundary."]
  | .validating n => some [.lit "a validator, not the steward, is judging #", .num n, .lit " against its Done when. Its verdict arrives as a message."]
  | .held n k =>
    some [.lit "#", .num n, .lit " is held for the principal (key ", .num k, .lit "). Only a resolution carrying key ", .num k,
          .lit " closes it: they answer with `lung-agent resolve ", .num k, .lit " \"...\"`."]
  | .closed n => some [.lit "#", .num n, .lit " closed (verified by a validator, noted on the ledger)."]
  | _ => none

/-- The words for a verb that succeeded (`none` for a refusal and for a listing). -/
def okWording (fresh : Bool) (r : Chief.Reply) : Option String := (okBody fresh r).map fun b => render (bracket b)

/-- What the model reads for a reply the handler found to be a success (the generic error for any other, as `Refusal.chiefWording` does). -/
def sayOk (fresh : Bool) (r : Chief.Reply) : String := (okWording fresh r).getD (render (bracket Refusal.generic))

/-- A confirmation is what the model reads; anything else reads as the generic error, so the model is never given an empty reply. -/
theorem sayOk_of_ok (fresh : Bool) (r : Chief.Reply) (s : String) (h : okWording fresh r = some s) : sayOk fresh r = s := by
  simp [sayOk, h]

theorem sayOk_of_none (fresh : Bool) (r : Chief.Reply) (h : okWording fresh r = none) : sayOk fresh r = "[tool error: unexpected reply]" := by
  simp [sayOk, h, Refusal.generic, Refusal.render_bracket, Refusal.render, Refusal.Seg.text]

theorem ok_bracketed (fresh : Bool) (r : Chief.Reply) (s : String) (h : okWording fresh r = some s) : ∃ body : String, s = "[" ++ body ++ "]" := by
  simp only [okWording, Option.map_eq_some_iff] at h
  obtain ⟨b, _, rfl⟩ := h
  exact ⟨render b, Refusal.render_bracket b⟩

/-- **A confirmation names its ask.** -/
theorem ok_names_ask (fresh : Bool) (r : Chief.Reply) (b : List Seg) (h : okBody fresh r = some b) : ∃ n, askOf r = some n ∧ Seg.num n ∈ b := by
  cases r <;> simp [okBody, askOf] at h ⊢ <;> (subst h; simp)

/-- **A hold names its key**, so the model can tell the principal what to answer with. -/
theorem held_names_key (fresh : Bool) (n k : Nat) (b : List Seg) (h : okBody fresh (.held n k) = some b) : Seg.num k ∈ b := by
  simp [okBody] at h
  subst h
  simp

/-- **No reply falls through**: a success has a confirmation here or is a listing; a refusal has none here (`Refusal.chiefWording` words it). -/
theorem ok_partition (fresh : Bool) (r : Chief.Reply) :
    (Refusal.chiefIsOk r = true → (okBody fresh r).isSome = true ∨ r = .listed ∨ ∃ n, r = .shown n) ∧ (Refusal.chiefIsOk r = false → okBody fresh r = none) := by
  cases r <;> simp [Refusal.chiefIsOk, okBody]

/-- **"Next: start_steward N" is legal where it is said**: in the state a take leaves, `Chief.verb` starts the steward (the record is assigned, and no steward of it runs). -/
theorem taken_next_legal (s : Chief.State) (n : Nat) (l i d : Bool) (st : Chief.State) (acts : List Chief.Act)
    (h : Chief.verb s (.take n l i d) = ⟨st, .taken n, acts⟩) (hrun : s.running.any (· == (n, Chief.Member.steward)) = false) :
    ∃ sid, (Chief.verb st (.startSteward n)).reply = .started n sid := by
  simp only [Chief.verb] at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  rename_i hfind hcap hl _ t heq
  have hst := congrArg Chief.Out.state h
  simp only [] at hst
  subst hst
  have hfn : s.find n = none := by simpa using hfind
  have ht : t.stage = .assigned := by
    simp only [Task.step] at heq
    split at heq <;> simp_all <;> (obtain ⟨_, rfl⟩ := heq; rfl)
  have hfind2 : ({ maxItems := s.maxItems, items := snoc { issue := n, task := t } s.items, running := s.running, nextKey := s.nextKey } : Chief.State).find n
      = some { issue := n, task := t } := by
    simp only [Chief.State.find, snoc_eq, List.find?_append]
    simp only [Chief.State.find] at hfn
    simp [hfn]
  simp only [Chief.verb, hfind2, hrun, ht]
  simp [Task.step, ht]

/-! ### The text of a hold and of a commission -/

/-- The pull request line of a hold: the pull request that delivers the work, when there is one. -/
def prTail (pr : String) : String := if pr.isEmpty then "" else " Pull request: " ++ pr

/-- What the principal reads when the chief holds an ask for a decision (posted to the ledger). -/
def holdText (n : Nat) (question options recommendation pr : String) : String :=
  question ++ "\n\nOptions: " ++ options ++ "\n\nRecommendation: " ++ recommendation ++ "\n\nStays stopped until answered: #" ++ toString n ++ "." ++ prTail pr

theorem holdText_question (n : Nat) (q o r pr : String) : ∃ b, holdText n q o r pr = q ++ b :=
  ⟨"\n\nOptions: " ++ o ++ "\n\nRecommendation: " ++ r ++ "\n\nStays stopped until answered: #" ++ toString n ++ "." ++ prTail pr, by simp [holdText, String.append_assoc]⟩

theorem holdText_options (n : Nat) (q o r pr : String) : ∃ a b, holdText n q o r pr = a ++ o ++ b :=
  ⟨q ++ "\n\nOptions: ", "\n\nRecommendation: " ++ r ++ "\n\nStays stopped until answered: #" ++ toString n ++ "." ++ prTail pr, by simp [holdText, String.append_assoc]⟩

theorem holdText_recommendation (n : Nat) (q o r pr : String) : ∃ a b, holdText n q o r pr = a ++ r ++ b :=
  ⟨q ++ "\n\nOptions: " ++ o ++ "\n\nRecommendation: ", "\n\nStays stopped until answered: #" ++ toString n ++ "." ++ prTail pr, by simp [holdText, String.append_assoc]⟩

theorem holdText_names_ask (n : Nat) (q o r pr : String) : ∃ a b, holdText n q o r pr = a ++ toString n ++ b :=
  ⟨q ++ "\n\nOptions: " ++ o ++ "\n\nRecommendation: " ++ r ++ "\n\nStays stopped until answered: #", "." ++ prTail pr, by simp [holdText, String.append_assoc]⟩

/-- The pull request that delivers the work is on the page when there is one. -/
theorem holdText_pr (n : Nat) (q o r pr : String) (h : pr.isEmpty = false) :
    ∃ a, holdText n q o r pr = a ++ pr :=
  ⟨q ++ "\n\nOptions: " ++ o ++ "\n\nRecommendation: " ++ r ++ "\n\nStays stopped until answered: #" ++ toString n ++ "." ++ " Pull request: ",
    by simp only [holdText, prTail, h, Bool.false_eq_true, ite_false, String.append_assoc]⟩

/-- What a steward is told when it is started for an ask (its commission). -/
def commission (n : Nat) (title intent doneWhen : String) : String :=
  "Work item #" ++ toString n ++ ": " ++ title ++ "\nIntent: " ++ intent ++ "\nDone when: " ++ doneWhen ++
    "\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome."

theorem commission_title (n : Nat) (t i d : String) : ∃ a b, commission n t i d = a ++ t ++ b :=
  ⟨"Work item #" ++ toString n ++ ": ", "\nIntent: " ++ i ++ "\nDone when: " ++ d ++ "\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome.",
    by simp [commission, String.append_assoc]⟩

theorem commission_intent (n : Nat) (t i d : String) : ∃ a b, commission n t i d = a ++ i ++ b :=
  ⟨"Work item #" ++ toString n ++ ": " ++ t ++ "\nIntent: ", "\nDone when: " ++ d ++ "\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome.",
    by simp [commission, String.append_assoc]⟩

theorem commission_done_when (n : Nat) (t i d : String) : ∃ a b, commission n t i d = a ++ d ++ b :=
  ⟨"Work item #" ++ toString n ++ ": " ++ t ++ "\nIntent: " ++ i ++ "\nDone when: ", "\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome.",
    by simp [commission, String.append_assoc]⟩

/-- The note the ledger gets when an ask closes. -/
def closedNote (verdict : String) : String := "done and verified: " ++ verdict

/-- The note carries the validator's verdict as it was recorded. -/
theorem closedNote_verdict (v : String) : ∃ a, closedNote v = a ++ v := ⟨"done and verified: ", rfl⟩

end LungSpec.ChiefSay
