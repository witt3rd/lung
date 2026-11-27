import LeanJson.Compat
import LungSpec.WorkLaunch
/-! # WorkLaunch: the spec against the claim's own lines for the agent's launch

`pool/claim` (the orchestrated block) builds the agent's launch from `launch="env ${aenv[*]}$ltail"`, the line `cleanenv=(); for v in $(compgen -e | grep -E '^(LUNG_|MOCK_)' | LC_ALL=C sort); ...`, the `wrapper='...'` assignment,
the `ej='{}'; for v in "${cleanenv[@]}"; do ...` loop, the `setkv=(TMPDIR=... )` array, the `for kv in "${setkv[@]}"; do ej=$(jq -c ...)` loop and the `agent:{command:["bash","-c",$wrapper,"_",$tooldir,$wall], cwd:$tooldir, ...}`
member of its `jq -n` program. This suite copies those lines into one bash script (`bashScript`, the claim's text with its inputs read from variables `T_*` and `p '.lung_bin'` read from `T_LUNGBIN`), runs it with the REAL bash, jq, compgen, grep and sort
in an environment of its own (`env -i`, so the ambient `LUNG_*`/`MOCK_*` names are exactly the case's), and compares the agent member it prints with `LungSpec.WorkLaunch`'s, as `jq -S -c` on both sides. The environment goes through
`WorkSpec.envObject`.  (`pool/claim` is deleted: the copies below are the record of what it did, and the wrapper text is now the spec's alone.)

The corpus has 20 fixed cases: no ambient variables, one, many in unsorted order and in byte order (upper before lower case, digits, the bare prefix), `MOCK_` names, a name that does not match (`LUNGX`, `lung_a`, `MY_LUNG_A`), an ambient name that is also a seam
(`LUNG_TASK_BIN`, `LUNG_PROVIDER`, `TMPDIR`), `LUNG_SESSION` with the switch on and off, a foreign project with repo, read-only paths and path, each alone, empty ones (not given), members with spaces and quotes, no members, and an odd wall.

Two mutants must be caught (the suite fails when they are not): the nulls assigned AFTER the seams (an ambient name that is also a seam is then null), and a launch string without the doppler tail. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkLaunchCheck
open LungSpec.WorkLaunch LungSpec.WorkSpec LeanJson.Compat

/-- One case: the ambient variable names of the claim's own environment, the session switch (`ses`), the seams' inputs, and the tool directory. -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The ambient variables the claim's own process has (all with a value). -/
  ambient : List String
  /-- `ses = 1`. -/
  session : Bool
  /-- The seams' inputs (`members` is `aenv`). -/
  seams : Seams
  /-- The tool directory (`$tooldir`). -/
  tooldir : String

/-- The claim's lines, copied: the launch string, `cleanenv`, the wrapper, the `ej` loops and the agent member of the spec. Inputs are read from `T_*` (`T_AENV` one member per line, `T_REPO` empty when the project is not foreign). -/
def bashScript : String := r##"aenv=(); [ -z "$T_AENV" ] || mapfile -t aenv <<<"$T_AENV"
scratch=$T_SCRATCH; ses=$T_SES; repo=$T_REPO; xro=$T_RO; xpath=$T_PATH; tooldir=$T_TOOLDIR
foreign=; [ -z "$repo" ] || foreign=1
ltail=" doppler run -p fleet -c dev_work --"
launch="env ${aenv[*]}$ltail"
model=; for m in "${aenv[@]}"; do case $m in LUNG_MODEL=*) model=${m#LUNG_MODEL=};; esac; done
provider=openrouter; case $model in copilot:*) provider=github-copilot;; esac
cleanenv=(); for v in $(compgen -e | grep -E '^(LUNG_|MOCK_)' | LC_ALL=C sort); do [ "$ses" = 1 ] && [ "$v" = LUNG_SESSION ] && continue; cleanenv+=(-u "$v"); done
  wrapper='cd "$1" && timeout --kill-after=20 "$2" mise exec -- scripts/task "${@:3}" 2>&1 | while IFS= read -r l; do printf "%s %s\n" "$EPOCHREALTIME" "$l"; done
  exit "${PIPESTATUS[0]}"'
  ej='{}'; for v in "${cleanenv[@]}"; do [ "$v" = -u ] || ej=$(jq -c --arg k "$v" '.[$k] = null' <<<"$ej"); done
  setkv=(TMPDIR="$scratch/tmp" LUNG_TASK_JOURNALS="$scratch/journals" LUNG_TASK_BIN="$T_LUNGBIN" LUNG_PROVIDER=$provider LUNG_TASK_LAUNCH="$launch" LUNG_TASK_SESSION=1 ${foreign:+LUNG_TASK_REPO="$repo"} ${xro:+LUNG_TASK_RO="$xro"} ${xpath:+LUNG_TASK_PATH="$xpath"})
  for kv in "${setkv[@]}"; do ej=$(jq -c --arg k "${kv%%=*}" --arg v "${kv#*=}" '.[$k] = $v' <<<"$ej"); done
jq -nc --argjson env "$ej" --arg tooldir "$tooldir" --arg wall "$T_WALL" --arg wrapper "$wrapper" '{command:["bash","-c",$wrapper,"_",$tooldir,$wall], cwd:$tooldir, env:$env}' | jq -S -c .
"##

/-- Run a program with arguments and a standard input: its standard output, or an error. -/
def run (cmd : String) (args : Array String) (input : String) : IO String := do
  let child ← IO.Process.spawn { cmd, args, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let out ← child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"{cmd} {args} failed ({rc}): {err}")
  pure out

/-- A text read back through `jq -S -c`: one spelling of one JSON. -/
def normalise (text : String) : IO String := do
  pure ((← run "jq" #["-S", "-c", "."] text).dropEndWhile (· == '\n')).toString

/-- The real script's agent member for a case, in an environment of its own. -/
def real (c : Case) : IO String := do
  let path := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  let s := c.seams
  let vars := #[s!"PATH={path}", s!"T_AENV={"\n".intercalate (s.members.map item)}", s!"T_SCRATCH={s.scratch}", s!"T_SES={if c.session then "1" else "0"}",
    s!"T_REPO={s.repo.getD ""}", s!"T_RO={s.ro.getD ""}", s!"T_PATH={s.path.getD ""}", s!"T_TOOLDIR={c.tooldir}", s!"T_LUNGBIN={s.lungBin}", s!"T_WALL={s.wall}"]
  let amb := (c.ambient.map fun n => s!"{n}=ambient").toArray
  let out ← run "env" (#["-i"] ++ vars ++ amb ++ #["bash", "-c", bashScript]) ""
  pure (out.dropEndWhile (· == '\n')).toString

/-- The spec's agent member for a case, through an environment builder (the mutants replace it). -/
def specMember (envf : List String → Bool → Seams → List (String × Option String)) (c : Case) : IO String :=
  normalise (Json.mkObj [("command", strArr (agentCommand c.tooldir c.seams.wall)), ("cwd", Json.str c.tooldir),
    ("env", envObject (envf c.ambient c.session c.seams))]).compress

/-- Mutant 1: the nulls assigned AFTER the seams. -/
def nullsAfter (names : List String) (session : Bool) (s : Seams) : List (String × Option String) :=
  (seams s).map (fun kv => (kv.1, some kv.2)) ++ (strip names session).map (fun n => (n, none))

/-- Mutant 2: a launch string without the doppler tail. -/
def noTail (names : List String) (session : Bool) (s : Seams) : List (String × Option String) :=
  (strip names session).map (fun n => (n, none)) ++ (seamsWith (launchWith "") s).map (fun kv => (kv.1, some kv.2))

/-- A case with the common inputs. -/
def mk (name : String) (ambient : List String) (session : Bool) (members : List (String × String)) (repo ro path : Option String := none)
    (wall : String := "900") : Case :=
  { name, ambient, session, tooldir := "/tools/lung",
    seams := { scratch := "/s/x", lungBin := "/bin/lung", members, repo, ro, path, wall } }

/-- The members of a plain worker. -/
def plain : List (String × String) := [("LUNG_POOL", "pool"), ("LUNG_MODEL", "m/x"), ("LUNG_FUSE_USD", "2")]

/-- The corpus. -/
def cases : List Case :=
  [mk "no-ambient" [] false plain,
   mk "one" ["LUNG_HOME"] false plain,
   mk "many-unsorted" ["MOCK_Z", "LUNG_B", "LUNG_A", "MOCK_A", "LUNG_C_D"] false plain,
   mk "byte-order" ["LUNG_b", "LUNG_B", "LUNG_1", "LUNG_a", "LUNG__", "LUNG_", "MOCK_a", "MOCK_B"] false plain,
   mk "mock-only" ["MOCK_PORT", "MOCK_MODE"] true plain,
   mk "not-matching" ["LUNGX", "lung_a", "MY_LUNG_A", "MOCKX", "mock_a", "XLUNG_", "HOME"] false plain,
   mk "ambient-seam-bin" ["LUNG_TASK_BIN", "LUNG_TASK_LAUNCH", "LUNG_PROVIDER"] false plain,
   mk "ambient-seam-tmpdir" ["TMPDIR", "LUNG_TASK_LAUNCH", "LUNG_TASK_SESSION"] true plain,
   mk "session-on" ["LUNG_SESSION", "LUNG_A"] true (plain ++ [("LUNG_SESSION", "1")]),
   mk "session-off" ["LUNG_SESSION", "LUNG_A"] false plain,
   mk "session-on-only-session" ["LUNG_SESSION"] true plain,
   mk "foreign-all" ["LUNG_A", "LUNG_TASK_REPO", "LUNG_TASK_RO", "LUNG_TASK_PATH"] false plain (some "/home/dt/repos/other") (some "/t/a:/t/b") (some "/t/a/bin:/t/b/bin"),
   mk "foreign-repo-only" [] false plain (some "/r") none none,
   mk "foreign-ro-only" [] false plain none (some "/ro/one") none,
   mk "foreign-path-only" ["LUNG_X"] true plain none none (some "/p/bin"),
   mk "empty-optionals" [] false plain (some "") (some "") (some ""),
   mk "ro-with-space" [] false plain (some "/r") (some "/a b:/c") none,
   mk "no-members" ["LUNG_A"] false [],
   mk "copilot-spec" ["LUNG_PROVIDER"] false [("LUNG_MODEL", "m/x"), ("LUNG_MODEL", "copilot:claude-x"), ("LUNG_OAUTH_DIR", "/o")],
   mk "openrouter-spec" [] false [("LUNG_MODEL", "openrouter:m/x"), ("LUNG_OAUTH_DIR", "/o")],
   mk "copilot-then-plain" [] false [("LUNG_MODEL", "copilot:c"), ("LUNG_MODEL", "plain/m")],
   mk "members-spaces-quotes" ["MOCK_A"] true [("LUNG_X", "a b"), ("LUNG_Y", "it's \"q\""), ("LUNG_Z", ""), ("LUNG_X", "last")] none none none "21600",
   mk "odd-wall" [] false plain none none none "0"]

/-- The cases on which a spec's environment builder differs from the claim's lines. -/
def check (envf : List String → Bool → Seams → List (String × Option String)) : IO (List String) := do
  let mut out := []
  for c in cases do
    let want ← real c
    let got ← specMember envf c
    if want != got then out := out ++ [s!"{c.name}:\n  claim {want}\n  spec  {got}"]
  pure out

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 15 then IO.eprintln s!"[work-launch] {cases.length} cases: fewer than 15"; bad := bad + 1
  for d in (← check envList) do IO.eprintln s!"[work-launch] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  if (← check nullsAfter).isEmpty then IO.eprintln "[work-launch] nulls after the seams pass (the suite cannot fail)"; bad := bad + 1
  if (← check noTail).isEmpty then IO.eprintln "[work-launch] a launch without the doppler tail passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkLaunchCheck
