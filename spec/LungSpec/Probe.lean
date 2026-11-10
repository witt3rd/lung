import LungSpec.Host
import LungSpec.Outcome
namespace LungSpec.Session
open Lean
open LungSpec LungSpec.System LungSpec.Outcome

def roundKind : String := "round"
def roundRecord (o : Outcome) : Entry := .record roundKind o.toJson.compress

def kindOf : Entry → Option Bool
  | .record "round" _ => some true
  | .record "outcome" _ => some false
  | _ => none

def endsOf : List Entry → List Bool
  | [] => []
  | x :: xs => (match kindOf x with
    | some b => [b]
    | none => []) ++ endsOf xs

def runEnded (log : List Entry) : Bool := (endsOf log).contains false
def roundEnded (log : List Entry) : Bool :=
  match endsOf log with
  | true :: _ => true
  | _ => false

theorem kindOf_ev (e : SEvent) (s : Option String) : kindOf (Entry.ev e s) = none := by
  cases e <;> rfl
end LungSpec.Session
