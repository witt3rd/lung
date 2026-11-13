import Lean.Data.Json
import VbmOrchestrator
/-! # The orchestrator's lander port: `land-direct --validate` and `--push SHA`, as typed events

The lander's last stdout line is a typed JSON summary (vbm-land `docs`, "Two steps, and a summary a program can read"): a `result` from a closed set, the `exit` code, and typed fields. This
module runs the lander and maps that summary to the machine's events; nothing in it reads prose. The `reason` and the failing stage's whole `log`, and the process's stderr, are CARRIED as the
text of a report (a person or the agent reads them); no decision depends on a word of them. A summary that is missing, is not JSON, names an unknown result or disagrees with the process's exit
code is the lander being unavailable, never guessed at. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateLander
open Lean VbmOrchestrator

/-- The closed set of results the lander's summary names. -/
inductive LandResult where
  | landed | validated | tier1 | conflict | refused | moved | held | unvalidated | error | checked
  deriving DecidableEq, Repr

def LandResult.ofName? : String → Option LandResult
  | "landed" => some .landed | "validated" => some .validated | "tier1" => some .tier1 | "conflict" => some .conflict
  | "refused" => some .refused | "moved" => some .moved | "held" => some .held | "unvalidated" => some .unvalidated
  | "error" => some .error | "checked" => some .checked | _ => none

/-- The typed summary: what a caller decides on. -/
structure Summary where
  result : LandResult
  exit : Nat
  sha : Option String
  reason : Option String
  log : Option String
  files : List String
  deriving Repr

def optStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def Summary.ofJson (j : Json) : Except String Summary := do
  let rn ← (← j.getObjVal? "result").getStr?
  let some result := LandResult.ofName? rn | throw s!"the lander's result {rn} is not one it documents"
  let files ← match j.getObjVal? "files" with
    | .ok a => (← a.getArr?).toList.mapM fun x => x.getStr?
    | .error _ => pure []
  pure { result, exit := ← (← j.getObjVal? "exit").getNat?, sha := optStr j "sha", reason := optStr j "reason", log := optStr j "log", files }

/-- The report a failed validation carries: the stage's whole log when it can be read, else the reason. -/
def reportOf (s : Summary) (log : Option String) : String := log.getD (s.reason.getD "the lander gave no report")

/-- Nothing but whitespace. -/
def blank (s : String) : Bool := s.all Char.isWhitespace

/-- What the lander said, as text for a person: the reason, then what it printed on stderr. -/
def carried (s : Summary) (stderr : String) : String :=
  s.reason.getD "the lander gave no reason" ++ (if blank stderr then "" else "\n" ++ stderr)

def toValidate (s : Summary) (log : Option String) (stderr : String) : ValidateResult :=
  match s.result with
  | .validated => match s.sha with
    | some c => .passed c
    | none => .unavailable "the lander said validated but named no commit"
  | .tier1 => .failed (reportOf s log)
  | .conflict => .conflict (s.reason.getD "the change conflicts with the base" ++ (if s.files.isEmpty then "" else "\nconflicted files: " ++ " ".intercalate s.files))
  | .refused => .refused
  | .moved => .moved
  | _ => .unavailable (carried s stderr)

def toPush (s : Summary) (stderr : String) : PushResult :=
  match s.result with
  | .landed => match s.sha with
    | some c => .landed c
    | none => .refused "the lander said landed but named no commit"
  | .moved => .baseMoved
  | _ => .refused (carried s stderr)

/-- Run the lander in `dir` and read its typed summary; the process's stderr rides along as text. -/
def runLander (dir : String) (args : Array String) (command : Array String := #[".land/land-direct"]) : IO (Except String Summary × String) := do
  let (cmd, pre) := match command.toList with
    | c :: rest => (c, rest.toArray)
    | [] => (".land/land-direct", #[])
  let out ← IO.Process.output { cmd, args := pre ++ args, cwd := some dir }
  match (out.stdout.splitOn "\n").filter (· ≠ "") |>.getLast? with
  | none => pure (.error s!"the lander printed no summary (exit {out.exitCode})", out.stderr)
  | some l =>
    match Json.parse l >>= Summary.ofJson with
    | .error e => pure (.error s!"the lander's last line is not its summary: {e}", out.stderr)
    | .ok s =>
      if s.exit != out.exitCode.toNat then pure (.error s!"the lander's summary says exit {s.exit} but the process exited {out.exitCode}", out.stderr)
      else pure (.ok s, out.stderr)

/-- The validate port: `land-direct --validate COMMIT` in the worktree. -/
def validatePort (dir : String) (commit : String) (command : Array String := #[".land/land-direct"]) : IO Event := do
  let (r, err) ← runLander dir #["--validate", commit] command
  match r with
  | .error why => pure (.validated (.unavailable (why ++ (if blank err then "" else "\n" ++ err))))
  | .ok s =>
    let log ← match s.log with
      | some p => (do pure (some (← IO.FS.readFile p))) <|> pure none
      | none => pure none
    pure (.validated (toValidate s log err))

/-- The push port: `land-direct --push SHA`, exactly the commit validate returned. -/
def pushPort (dir : String) (sha : String) (command : Array String := #[".land/land-direct"]) : IO Event := do
  let (r, err) ← runLander dir #["--push", sha] command
  match r with
  | .error why => pure (.pushed (.refused (why ++ (if blank err then "" else "\n" ++ err))))
  | .ok s => pure (.pushed (toPush s err))

end Lung.OrchestrateLander
