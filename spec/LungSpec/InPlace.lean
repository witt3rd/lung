/-! # List edits that reuse their cells (decision 0008: the generated C should update state in place)

The fleet verbs keep their records in lists. `List.map`, `++` and `List.filter` compile to tail-recursive loops that build an
accumulator and reverse it, so every verb copied the whole list twice. These are the same functions written by structural recursion:
the compiler turns each cons cell into a reset/reuse, so on a list nobody else holds the edit happens in place (one traversal, no new
cells), and on a shared list it copies once. Each is *defined* to equal the library function (`modifyBy_eq`, `snoc_eq`, `keepIf_eq`), so
every theorem about the library function holds of these. The recursion depth is the list length, which the fleet caps (`maxTasks`,
`maxItems`; the running list holds at most one process per member). -/
namespace LungSpec
universe u
variable {α : Type u}

/-- Edit the elements that satisfy `p` with `f`, leaving the others and the order alone. -/
@[specialize] def modifyBy (p : α → Bool) (f : α → α) : List α → List α
  | [] => []
  | x :: xs => (if p x then f x else x) :: modifyBy p f xs

theorem modifyBy_eq (p : α → Bool) (f : α → α) (l : List α) : modifyBy p f l = l.map fun x => if p x then f x else x := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [modifyBy, ih]

/-- Add `a` at the end. -/
def snoc (a : α) : List α → List α
  | [] => [a]
  | x :: xs => x :: snoc a xs

theorem snoc_eq (a : α) (l : List α) : snoc a l = l ++ [a] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [snoc, ih]

/-- Keep the elements that satisfy `p`. -/
@[specialize] def keepIf (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: keepIf p xs else keepIf p xs

theorem keepIf_eq (p : α → Bool) (l : List α) : keepIf p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [keepIf, h, ih]

end LungSpec
