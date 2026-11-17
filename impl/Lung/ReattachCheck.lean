import LungSpec.Reattach
/-! # Reattach: the spec's verdict against the claim's `alive` and the real `/proc`

`pool/claim` re-attaches with `alive()` and the loop that calls it (grep `re-attach`). This suite compares `LungSpec.Reattach` with it three ways. (1) `statOf` against the REAL stat
text of the test process, of a spawned `sleep` and of a real zombie (a child that exited and is not waited for: `bash -c 'sleep 0 & echo $$ $!; exec sleep 5'`: the `sleep 0` is the
zombie of the `sleep 5`), the state and the start read by the claim's own shell extraction (`s=${s##*) }`, the first word, the 20th awk field). (2) `verdict` against a bash replica of the
claim's skip / alive / reap lines on a fixed corpus of records (a stat TEXT per record, written to a temporary directory this suite removes): pid present or absent, start present or absent,
ages 0, 29, 30, 31, running, sleeping, zombie, another start, no stat file, a command name with spaces and `)`. (3) the same verdict for the real processes: the record of the sleeper is
left alone, with a different start it is reaped, the zombie is reaped. Two mutants must be caught: ignoring the start time, and treating state Z as alive. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ReattachCheck
open LungSpec.Reattach

/-- The claim's `alive` and the loop's skip/leave/reap lines (pool/claim lines 121 and 125-126), on a stat file path in place of `/proc/$1/stat`. Prints skip, leave or reap. -/
def bashVerdict : String := "alive() { local s; s=$(cat \"$1\" 2>/dev/null) || return 1; s=${s##*) }; [ \"${s%% *}\" != Z ] && [ \"$(echo \"$s\" | awk '{print $20}')\" = \"$2\" ]; }
if [ \"$HASPID\" != 1 ] && [ \"$AGE\" -lt 30 ]; then echo skip; exit 0; fi
if [ \"$HASPID\" = 1 ] && alive \"$STATFILE\" \"$START\"; then echo leave; else echo reap; fi
"

/-- The claim's reading of a stat file: the state word and the 20th field after the `)`. -/
def bashFields : String := "s=$(cat \"$STATFILE\"); s=${s##*) }; echo \"${s%% *} $(echo \"$s\" | awk '{print $20}')\"
"

/-- One record of the corpus: a name, the record, and the stat text the process table holds for its pid (`none`: no stat file). -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The run record. -/
  record : Record
  /-- The stat file's text. -/
  stat : Option String

/-- The fixed corpus: at least fifteen records over every cell of the decision. -/
def cases : List Case :=
  [⟨"young-nopid", ⟨none, none, 0⟩, none⟩,
   ⟨"young29-nopid", ⟨none, none, 29⟩, none⟩,
   ⟨"old30-nopid", ⟨none, none, 30⟩, none⟩,
   ⟨"old31-nopid", ⟨none, none, 31⟩, none⟩,
   ⟨"old-nopid-stat", ⟨none, none, 500⟩, some (statText "x" 'S' 5)⟩,
   ⟨"young-nopid-start", ⟨none, some 5, 3⟩, some (statText "x" 'S' 5)⟩,
   ⟨"running", ⟨some 4242, some 5, 0⟩, some (statText "lung-work" 'R' 5)⟩,
   ⟨"sleeping", ⟨some 4242, some 5, 900⟩, some (statText "sleep" 'S' 5)⟩,
   ⟨"disk-wait", ⟨some 4242, some 5, 10⟩, some (statText "sleep" 'D' 5)⟩,
   ⟨"zombie", ⟨some 4242, some 5, 10⟩, some (statText "sleep" 'Z' 5)⟩,
   ⟨"zombie-other-start", ⟨some 4242, some 5, 10⟩, some (statText "sleep" 'Z' 6)⟩,
   ⟨"start-mismatch", ⟨some 4242, some 5, 10⟩, some (statText "sleep" 'S' 6)⟩,
   ⟨"start-mismatch-young", ⟨some 4242, some 5, 1⟩, some (statText "sleep" 'R' 4)⟩,
   ⟨"no-proc", ⟨some 4242, some 5, 10⟩, none⟩,
   ⟨"no-proc-young", ⟨some 4242, some 5, 0⟩, none⟩,
   ⟨"no-start-file", ⟨some 4242, none, 10⟩, some (statText "sleep" 'S' 5)⟩,
   ⟨"name-spaces", ⟨some 4242, some 77, 10⟩, some (statText "a b c" 'S' 77)⟩,
   ⟨"name-paren", ⟨some 4242, some 77, 10⟩, some (statText "x) Z (y" 'S' 77)⟩,
   ⟨"name-paren-mismatch", ⟨some 4242, some 77, 10⟩, some (statText "x) Z 1 2" 'R' 78)⟩,
   ⟨"name-fake-zombie", ⟨some 4242, some 77, 10⟩, some (statText ") Z (" 'R' 77)⟩]

/-- Run a bash script with the given environment; its stdout, trimmed. -/
def bash (script : String) (env : Array (String × Option String)) : IO String := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c", script], env := env }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed: {o.stderr}")
  pure o.stdout.trimAscii.toString

/-- The spec's verdict, spelled as the replica prints it. -/
def spell : Verdict → String
  | Verdict.skip => "skip"
  | Verdict.leave => "leave"
  | Verdict.reap => "reap"

/-- A variant that ignores the start time: the first mutant. -/
def mutantNoStart (r : Record) (proc : Option Proc) : Verdict :=
  match r.pid with
  | none => if r.ageSeconds < youngSeconds then Verdict.skip else Verdict.reap
  | some _ => match proc with
    | some p => if p.state != 'Z' then Verdict.leave else Verdict.reap
    | none => Verdict.reap

/-- A variant that treats state Z as alive: the second mutant. -/
def mutantZombieAlive (r : Record) (proc : Option Proc) : Verdict :=
  match r.pid with
  | none => if r.ageSeconds < youngSeconds then Verdict.skip else Verdict.reap
  | some _ => match r.start, proc with
    | some s, some p => if p.start == s then Verdict.leave else Verdict.reap
    | _, _ => Verdict.reap

/-- The replica's answer for a case; the stat text is written to `dir`. -/
def replica (dir : System.FilePath) (c : Case) : IO String := do
  let f := dir / (c.name ++ ".stat")
  match c.stat with
  | some t => IO.FS.writeFile f t
  | none => pure ()
  bash bashVerdict #[("HASPID", if c.record.pid.isSome then "1" else "0"), ("AGE", toString c.record.ageSeconds),
    ("START", (c.record.start.map toString).getD ""), ("STATFILE", (f.toString))]

/-- Compare a verdict function with the replica on the whole corpus: the names of the records where they differ. -/
def differ (dir : System.FilePath) (f : Record → Option Proc → Verdict) : IO (List String) := do
  let mut out := []
  for c in cases do
    let want ← replica dir c
    let got := spell (f c.record (c.stat.bind statOf))
    if want != got then out := out ++ [s!"{c.name}: bash {want}, spec {got}"]
  pure out

/-- The claim's reading of a real stat file (copied first, so it is the file of the process asked about) against `statOf`: the differences. -/
def fieldsDiffer (dir : System.FilePath) (what : String) (file : System.FilePath) : IO (List String) := do
  let text ← IO.FS.readFile file
  -- the shell reads a copy: `/proc/self` of a `cat` is the cat, not this process
  let copy := dir / (what ++ ".copy")
  IO.FS.writeFile copy text
  let want ← bash bashFields #[("STATFILE", copy.toString)]
  let got := match statOf text with
    | some p => String.singleton p.state ++ " " ++ toString p.start
    | none => "unreadable"
  pure (if want == got then [] else [s!"{what}: bash reads {want}, statOf reads {got}"])

def selfTest : IO UInt32 := do
  let mut bad := 0
  let dir ← IO.FS.createTempDir
  try
    if cases.length < 15 then IO.eprintln s!"[reattach] {cases.length} cases: fewer than 15"; bad := bad + 1
    for d in (← differ dir verdict).map id do IO.eprintln s!"[reattach] {d}"; bad := bad + 1
    -- the suite can fail: both mutants must be caught
    if (← differ dir mutantNoStart).isEmpty then IO.eprintln "[reattach] a verdict that ignores the start time passes (the suite cannot fail)"; bad := bad + 1
    if (← differ dir mutantZombieAlive).isEmpty then IO.eprintln "[reattach] a verdict that treats Z as alive passes (the suite cannot fail)"; bad := bad + 1
    -- the real /proc: this process
    for d in (← fieldsDiffer dir "self" "/proc/self/stat") do IO.eprintln s!"[reattach] {d}"; bad := bad + 1
    -- a spawned sleeper and the zombie it leaves
    let child ← IO.Process.spawn { cmd := "bash", args := #["-c", "sleep 0 & echo $$ $!; exec sleep 5"], stdout := .piped }
    try
      let line ← child.stdout.getLine
      let ws := line.trimAscii.toString.splitOn " "
      match ws with
      | [sp, zp] =>
        IO.sleep 600
        let sFile : System.FilePath := s!"/proc/{sp}/stat"
        let zFile : System.FilePath := s!"/proc/{zp}/stat"
        for d in (← fieldsDiffer dir "sleeper" sFile) ++ (← fieldsDiffer dir "zombie" zFile) do IO.eprintln s!"[reattach] {d}"; bad := bad + 1
        let sp' := (← IO.FS.readFile sFile) |> statOf
        let zp' := (← IO.FS.readFile zFile) |> statOf
        match sp', zp' with
        | some s, some z =>
          if s.state == 'Z' then IO.eprintln "[reattach] the sleeper reads as a zombie"; bad := bad + 1
          if z.state != 'Z' then IO.eprintln s!"[reattach] the child that exited reads as {z.state}, not Z"; bad := bad + 1
          let rec' (st : Nat) : Record := ⟨some 1, some st, 100⟩
          if verdict (rec' s.start) (some s) != Verdict.leave then IO.eprintln "[reattach] the real sleeper is not left alone"; bad := bad + 1
          if verdict (rec' (s.start + 1)) (some s) != Verdict.reap then IO.eprintln "[reattach] a reused pid is not reaped"; bad := bad + 1
          if verdict (rec' z.start) (some z) != Verdict.reap then IO.eprintln "[reattach] the real zombie is not reaped"; bad := bad + 1
          if mutantZombieAlive (rec' z.start) (some z) != Verdict.leave then IO.eprintln "[reattach] the Z mutant does not call the real zombie alive"; bad := bad + 1
        | _, _ => IO.eprintln "[reattach] a real stat file did not parse"; bad := bad + 1
      | _ => IO.eprintln s!"[reattach] the spawned shell printed {line}"; bad := bad + 1
    finally
      child.kill
      let _ ← child.wait
  finally
    IO.FS.removeDirAll dir
  pure (if bad == 0 then 0 else 1)

end Lung.ReattachCheck
