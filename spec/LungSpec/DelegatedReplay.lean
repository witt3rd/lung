import LungSpec.Session
import LeanJson.Compat

/-! USER_STORIES.md 4.2.1, docs/memory-wire.md B/C: “Respect withdrawal of
 delegated access, including on replay”. A trusted launcher identifies the
 principal, assignment and authority revision, and a trusted port checks that
 the entire assignment is still current. None is inferred from memory data.
 A private session without a delegation is not a delegated session. The host
 must retire legacy delegated journals: no historical binding can be invented.
 The port must invalidate the revision on any narrowing, including derivative
 or model permissions. The proof assumes truthful, current port observations. -/
namespace LungSpec.DelegatedReplay
open LeanJson.Compat

def variableName := "LUNG_DELEGATION"
def portName := "LUNG_DELEGATION_CHECK"
def refusal := "delegated replay authority unavailable or changed; use a fresh authorized assignment"

structure Binding where
  principal : String
  assignment : String
  revision : String
  deriving DecidableEq

def Binding.encode (b : Binding) : String :=
  (Json.arr #[.str b.principal, .str b.assignment, .str b.revision]).compress

private def fields (raw : String) : Option Binding := do
  let .arr #[.str p,.str a,.str r] ← (Json.parse raw).toOption | none
  guard ([p,a,r].all fun s => !s.trimAscii.isEmpty && !s.contains '\x00')
  return ⟨p,a,r⟩

def parse (raw : String) := (fields raw).filter fun b => b.encode == raw

def marker (b : Binding) : Entry := .record "delegation.binding" b.encode

def bindings (es : List Entry) := es.filterMap fun
  | .record "delegation.binding" raw => some (parse raw)
  | _ => none

/-- Each prior delegated context requires exactly its single original binding.
A fresh assignment may start a new signed journal, not adopt an old one. -/
def aligned (signed : Bool) (prior : Option (List Entry)) (current : Option Binding) : Bool :=
  match prior, current with
  | none, none => true
  | none, some _ => signed
  | some es, none => (bindings es).isEmpty
  | some es, some b => signed && decide (bindings es = [some b])

theorem replay_iff (signed : Bool) (es : List Entry) (b : Binding) :
    aligned signed (some es) (some b) = true ↔ signed = true ∧ bindings es = [some b] := by
  simp [aligned]

theorem removal_refused (signed : Bool) (pre post : List Entry) (b : Binding) :
    aligned signed (some (pre ++ marker b :: post)) none = false := by
  simp [aligned, bindings, marker]

/-- Empty environment, no journal, model request or credential passed. The
host binds this command to the authenticated launcher, not to the checkout. -/
def check {m : Type → Type} [Monad m] (run : String → String → m IO.Process.Output)
    (raw port : Option String) (signed : Bool) (prior : Option (List Entry)) :
    m (Except String (Option Entry)) := do
  match raw, port with
  | none, none =>
    if aligned signed prior none then return .ok none else return .error refusal
  | some s, some cmd =>
    let some b := parse s | return .error refusal
    unless cmd.startsWith "/" && aligned signed prior (some b) do return .error refusal
    let out ← run cmd b.encode
    unless out.exitCode == 0 && out.stdout == b.encode ++ "\n" do return .error refusal
    return .ok (if prior.isNone then some (marker b) else none)
  | _, _ => return .error refusal

/-- The replay decision itself, including the independent current observation.
An unchanged signed header is necessary but not sufficient. -/
theorem checked_iff (run : String → String → IO.Process.Output) (raw cmd : String)
    (signed : Bool) (es : List Entry) :
    check (m := Id) run (some raw) (some cmd) signed (some es) = .ok none ↔
    ∃ b, parse raw = some b ∧ cmd.startsWith "/" = true ∧ signed = true ∧
      bindings es = [some b] ∧ (run cmd b.encode).exitCode = 0 ∧
      (run cmd b.encode).stdout = b.encode ++ "\n" := by
  cases h : parse raw <;> simp [check, h, replay_iff, bind, pure]
  grind

/-- Supplying a delegation explicitly identifies institutional work. A
legacy journal cannot acquire a binding by being resumed under that grant. -/
theorem unmarked (run : String → String → IO.Process.Output) (raw : String) (cmd : Option String)
    (signed : Bool) (es : List Entry) (h : bindings es = []) :
    check (m := Id) run (some raw) cmd signed (some es) = .error refusal := by
  cases cmd <;> cases hp : parse raw <;> simp [check, hp, aligned, h, pure]

example : bindings [] = [] := rfl

theorem missing_port (run : String → String → IO.Process.Output) (raw : String)
    (signed : Bool) (prior : Option (List Entry)) :
    check (m := Id) run (some raw) none signed prior = .error refusal := rfl

theorem missing_binding (run : String → String → IO.Process.Output) (cmd : String)
    (signed : Bool) (prior : Option (List Entry)) :
    check (m := Id) run none (some cmd) signed prior = .error refusal := rfl

theorem unassigned (run : String → String → IO.Process.Output) (signed : Bool) (es : List Entry) :
    check (m := Id) run none none signed (some es) = .ok none ↔ bindings es = [] := by
  simp [check, aligned, pure]

theorem created (run : String → String → IO.Process.Output) (raw cmd : String) (signed : Bool) (e : Entry)
    (h : check (m := Id) run (some raw) (some cmd) signed none = .ok (some e)) :
    ∃ b, parse raw = some b ∧ e = marker b ∧ signed = true ∧ cmd.startsWith "/" = true ∧
      (run cmd b.encode).exitCode = 0 ∧ (run cmd b.encode).stdout = b.encode ++ "\n" := by
  cases hp : parse raw <;> simp [check, hp, aligned, pure, bind] at h ⊢ <;> grind

theorem roundtrip (raw : String) (b : Binding) (h : parse raw = some b) : parse b.encode = some b := by
  have eq : b.encode = raw := by
    simp [parse, Option.filter_eq_some_iff] at h
    exact h.2
  rw [eq]; exact h

/-- With the same positive observation, the newly issued marker admits replay. -/
theorem create_replay (run : String → String → IO.Process.Output) (raw cmd : String) (signed : Bool) (e : Entry)
    (h : check (m := Id) run (some raw) (some cmd) signed none = .ok (some e)) :
    check (m := Id) run (some raw) (some cmd) signed (some [e]) = .ok none := by
  obtain ⟨b,hp,rfl,hs,hc,he,ho⟩ := created _ _ _ _ _ h
  apply (checked_iff ..).mpr
  exact ⟨b,hp,hc,hs,by simp [bindings,marker,roundtrip _ _ hp],he,ho⟩

/-- Every transport attempt takes a new observation, including retries. -/
def beforeSend {m : Type → Type} [Monad m] {α : Type}
    (run : String → String → m IO.Process.Output) (raw port : Option String)
    (signed : Bool) (es : List Entry) (deny : String → m α) (send : Unit → m α) : m α := do
  match ← check run raw port signed (some es) with
  | .ok _ => send ()
  | .error reason => deny reason

theorem no_send {α : Type} (run : String → String → IO.Process.Output) (raw port : Option String)
    (signed : Bool) (es : List Entry) (deny : String → α) (send : Unit → α)
    (h : check (m := Id) run raw port signed (some es) = .error refusal) :
    beforeSend (m := Id) run raw port signed es deny send = deny refusal := by
  simp [beforeSend, h, bind]

example : check (m := Id) (fun _ _ => ⟨1,"",""⟩) (some "invalid") none true (some []) =
    .error refusal := rfl

private def sample : Binding := ⟨"reader","job","revision"⟩
private def accepted (_ s : String) : IO.Process.Output := ⟨0,s ++ "\n",""⟩
#guard aligned true (some [marker sample]) (some sample)
#guard parse sample.encode == some sample
#guard (check (m := Id) accepted (some sample.encode) (some "/port") true none).toOption.join.isSome
#guard (check (m := Id) accepted (some sample.encode) (some "/port") true
  (some [marker sample])).toOption.isSome
#guard (check (m := Id) accepted (some sample.encode) (some "/port") true
  (some [marker sample,marker sample])).toOption.isNone
#guard (check (m := Id) accepted none none true (some [marker sample])).toOption.isNone
#guard (check (m := Id) accepted none none true (some [])).toOption.isSome
end LungSpec.DelegatedReplay
