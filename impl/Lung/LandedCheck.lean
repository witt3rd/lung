import LungSpec
/-! # What counts as "the work landed", case by case (decision 0007: the evidence moved into the spec)

`LungSpec.ChiefLanded` decides the proof `Chief.verb`'s close takes; its theorems say a verified ask has landed only on a MERGED pull request or a
judgement on main. They do not say the table of cases is the one the handler always had. This suite pins it: each row is what `Chief.call`'s close decided
before the move (a verified ask with a pull request lands only if `gh` exited 0 and printed MERGED; with none, only if the judged ref is empty or `main`;
an unverified ask or an unknown one needs no evidence; `gh` is asked exactly when a verified ask has a pull request). Test code: not part of what `lung-agent`
executes. -/
namespace Lung.LandedCheck
open LungSpec LungSpec.ChiefLanded

/-- (stage, pull request, judged ref, what gh gave when it was asked, does gh need asking, landed) -/
def cases : List (Option Stage × String × String × Option (UInt32 × String) × Bool × Bool) := [
  (none, "", "", none, false, true), (none, "https://h/p/1", "agent/x", none, false, true),
  (some .assigned, "", "", none, false, true), (some .active, "https://h/p/1", "agent/x", none, false, true), (some .held, "", "agent/x", none, false, true),
  (some .stalled, "p", "r", none, false, true), (some .failed, "p", "r", none, false, true), (some .retired, "", "", none, false, true),
  (some .done, "", "", none, false, true), (some .done, "", "main", none, false, true), (some .done, "", "agent/x", none, false, false),
  (some .done, "", "mainx", none, false, false), (some .done, "", "Main", none, false, false), (some .done, "", " main", none, false, false),
  (some .done, "https://h/p/1", "agent/x", some (0, "MERGED\n"), true, true), (some .done, "https://h/p/1", "", some (0, "MERGED"), true, true),
  (some .done, "https://h/p/1", "main", some (0, " MERGED \n"), true, true), (some .done, "https://h/p/1", "agent/x", some (0, "OPEN\n"), true, false),
  (some .done, "https://h/p/1", "agent/x", some (0, "CLOSED"), true, false), (some .done, "https://h/p/1", "agent/x", some (0, ""), true, false),
  (some .done, "https://h/p/1", "agent/x", some (0, "merged"), true, false), (some .done, "https://h/p/1", "agent/x", some (0, "MERGED OPEN"), true, false),
  (some .done, "https://h/p/1", "agent/x", some (1, "MERGED"), true, false), (some .done, "https://h/p/1", "agent/x", some (128, ""), true, false),
  (some .done, "https://h/p/1", "agent/x", none, true, false), (some .done, "p", "main", some (1, "MERGED\n"), true, false)]

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (st, pr, ref, gh, asks, want) in cases do
    let plan := need st pr ref
    let asked := match plan with | .prState => true | .settled _ => false
    if asked != asks then IO.eprintln s!"[landed] {repr (st.map Refusal.stageName)} {pr} {ref}: gh asked {asked}, wanted {asks}"; bad := bad + 1
    let got := landedOf plan (gh.map fun (rc, out) => { rc, out })
    if got != want then IO.eprintln s!"[landed] {repr (st.map Refusal.stageName)} {pr} {ref} {gh}: wanted {want}, got {got}"; bad := bad + 1
  if bad == 0 then IO.println s!"landed: {cases.length} cases of the landing evidence decide as before: ok"
  return if bad == 0 then 0 else 1

end Lung.LandedCheck
