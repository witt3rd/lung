import LungSpec
import Lung.ReadingCheck
/-! # What the steward is told when a member ends, byte for byte (decision 0007: the wording moved into the spec)

`LungSpec.Settle` words the steward's message and proves the verb it names is one the step does not refuse. This suite pins the bytes: the
`Legacy` messages below are `Fleet.settle`'s, `Fleet.report`'s and `Fleet.open`'s own text as it stood before the move (kept verbatim as the
reference), and every member's end of the corpus (`ReadingCheck`'s outputs, errs and exit codes) is worded through the spec and compared with them,
in every state the task can be in. Where the old text told the steward to call a verb the task's stage refuses (the one deliberate change), the
message must be the old text up to the verb, then the stage the task is in; those cases are also pinned as literals. Test code: not part of what
`lung-agent` executes. -/
namespace Lung.SettleCheck
open LungSpec LungSpec.Steward LungSpec.Reading LungSpec.Settle

namespace Legacy
/-- The old message as (what precedes the verb sentence, the verb sentence); the old text was their concatenation in brackets. -/
def msg (id : Nat) (kind : Member) (rc : UInt32) (out err author wt : String) : String × String :=
  let all := out ++ "\n" ++ err
  match kind with
  | .crew =>
    let wt' := if (Reading.between out "task: worktree ").isEmpty then wt else Reading.between out "task: worktree "
    if out.contains "committed on agent/" then
      (s!"task {id}: the crew coder finished and committed on its branch (worktree {wt'}).", s!" Next: validate_task {id}.")
    else (s!"task {id}: the crew coder ended without a commit (exit {rc}); the task is failed. {Reading.lastLines all 4}", "")
  | .validator =>
    let (pass, line) := Reading.verdict out
    let said := if line.isEmpty then s!"no VERDICT line: {Reading.lastLines out 3}" else line
    if pass then
      (s!"task {id}: validator PASSED it (validator #{Steward.validatorOf id}, not the author #{author}).",
       s!" The task is done; landing it needs the principal's authority: land_task {id}.")
    else (s!"task {id}: validator did NOT pass it: {said}.", s!" Use rework_task {id} with instructions, or stop_task {id}.")
  | .deliver =>
    let url := Reading.between out "PR: "
    if url.isEmpty then (s!"task {id}: delivery opened no PR (exit {rc}); the task stays done. {Reading.lastLines all 6}", "")
    else (s!"task {id}: delivered as a pull request. PR: {url}. It stays done: merging it is the principal's.", "")
  | .land =>
    if rc == 0 && all.contains "Merged to main" then (s!"task {id}: landed (merged to main) and retired.", "")
    else (s!"task {id}: landing failed (exit {rc}); the task stays done. {Reading.lastLines all 6}", "")
end Legacy

/-- A steward holding task 7 at a stage, its crew finished or not. -/
def stateAt (st : Stage) (crewDone : Bool) (kind : Member) : State :=
  { maxTasks := 5, slots := [{ id := 7, task := { stage := st, author := some (authorOf 7) }, crewDone := crewDone }], running := [(7, kind)] }

def stages : List Stage := [.assigned, .active, .held, .stalled, .done, .failed, .retired]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for st in stages do
    for crewDone in [false, true] do
      for out in ReadingCheck.outs do
        for err in ReadingCheck.errs.take 3 do
          for rc in [0, 1] do
            for k in [Member.crew, .validator, .land, .deliver] do
              n := n + 1
              let pre := stateAt st crewDone k
              let rd := Reading.read 7 k rc out err
              let c : Ctx := { id := 7, rc, out, err, author := 1014, worktree := "/rec/wt", pre }
              let (pfx, hint) := Legacy.msg 7 k rc out err "1014" "/rec/wt"
              -- the verb the old text names is legal exactly when the step says so; here it is by the table of the ladder
              let after := match (memberDone pre rd.ev).slots with | sl :: _ => sl.task.stage | [] => .spawned
              let legalHere := match k, rd.ev with
                | .crew, .crewDone _ true => st == .active          -- validate: active (and the crew has finished: it just did)
                | .validator, .validatorDone _ true => after == .done
                | .validator, .validatorDone _ false => st == .active   -- rework needs an active task (stop is legal from it too)
                | _, _ => true
              let want :=
                if hint.isEmpty || legalHere then "[" ++ pfx ++ hint ++ "]"
                else "[" ++ pfx ++ s!" The task is '{Refusal.stageName after}' now." ++ "]"
              let got := wording c rd
              if got != want then
                IO.eprintln s!"[settle] {repr got} <> {repr want} (stage {Refusal.stageName st}, {repr out})"; bad := bad + 1
  -- the cases the old text got wrong, as literals: a crew coder that commits after its task was stopped; a validator that passes a stopped task
  let c : Ctx := { id := 7, rc := 0, out := "task: worktree /w\ncommitted on agent/t1", err := "", author := 1014, worktree := "", pre := stateAt .failed true .crew }
  let g1 := wording c (Reading.read 7 .crew 0 c.out "")
  if g1 != "[task 7: the crew coder finished and committed on its branch (worktree /w). The task is 'failed' now.]" then
    IO.eprintln s!"[settle] stopped task, crew commit: {g1}"; bad := bad + 1
  let c2 : Ctx := { c with out := "VERDICT: PASS", pre := stateAt .failed true .validator }
  let g2 := wording c2 (Reading.read 7 .validator 0 c2.out "")
  if g2 != "[task 7: validator PASSED it (validator #1015, not the author #1014). The task is 'failed' now.]" then
    IO.eprintln s!"[settle] stopped task, validator pass: {g2}"; bad := bad + 1
  -- the ordinary case, as a literal
  let c3 : Ctx := { c with pre := stateAt .active false .crew }
  let g3 := wording c3 (Reading.read 7 .crew 0 c3.out "")
  if g3 != "[task 7: the crew coder finished and committed on its branch (worktree /w). Next: validate_task 7.]" then
    IO.eprintln s!"[settle] ordinary crew commit: {g3}"; bad := bad + 1
  -- the messages that are not a member's end
  if Settle.noRecord 4 != "[task 4: finished, but no such record]" then IO.eprintln "[settle] noRecord"; bad := bad + 1
  if Settle.failedToRun 4 "crew" "boom" != "[task 4: the crew process failed to run: boom]" then IO.eprintln "[settle] failedToRun"; bad := bad + 1
  if Settle.recovered 4 .active != "[recovered: task #4 is active in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 4, then rework_task it or stop_task it.]" then
    IO.eprintln "[settle] recovered"; bad := bad + 1
  if bad == 0 then IO.println s!"settle: {n} member ends worded in every stage as the handlers worded them (a verb that the stage refuses is no longer named): ok"
  return if bad == 0 then 0 else 1

end Lung.SettleCheck
