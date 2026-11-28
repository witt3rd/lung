import LungSpec.DeploymentManifest
/-! # `Lung.DeploymentManifestCheck`: gate `scripts/roll-host.sh` and `pool/sql/grants.sql` against `LungSpec.DeploymentManifest`

Reads `scripts/roll-host.sh` and `pool/sql/grants.sql` on disk and verifies:
1. `scripts/roll-host.sh`'s `bins=(...)` line matches `LungSpec.DeploymentManifest.rollBins` (every manifest binary is rolled, no drift).
2. `pool/sql/grants.sql` grants every `(object, role, privilege)` declared in `LungSpec.DeploymentManifest.grants`,
   revokes `PUBLIC` on `schema lung`, tables, and functions, and revokes `lung.host()` / `lung.qcheck(text)` from `host_grp` and `door_grp`.
3. `impl/Lung/ServeMain.lean` invokes only `lung-*` binaries that belong to `LungSpec.DeploymentManifest.rollBins`.
4. Mutant checks (must fail):
   - omitting `"lung-steward"` from `bins` fails the roll-host check;
   - omitting `lung.reap(text)` from `grants.sql` fails the grants check;
   - omitting `grant select on all tables in schema lung` fails the grants check.

Test code: run by `lung-check` in Tier 1, never linked into `lung-agent`. -/
namespace Lung.DeploymentManifestCheck
open LungSpec.DeploymentManifest

private def trimStr (s : String) : String := s.trimAscii.toString

/-- Extract the tokens inside `bins=(...)` from `scripts/roll-host.sh`. -/
def parseRollBins (text : String) : Option (List String) :=
  let lines := text.splitOn "\n"
  lines.findSome? fun line =>
    let t := trimStr line
    if t.startsWith "bins=(" && t.endsWith ")" then
      let inner := ((t.drop 6).dropEnd 1).toString
      some ((inner.splitOn " ").filter (fun s => !s.isEmpty))
    else none

/-- Check that `scripts/roll-host.sh` rolls every binary in `rollBins` (exact set equality, preserving manifest order or containing all). -/
def checkRollHost (text : String) : Except String Unit := do
  let some found := parseRollBins text | .error "roll-host.sh: missing `bins=(...)` line"
  let missing := rollBins.filter (fun b => !found.contains b)
  let extra := found.filter (fun b => !rollBins.contains b)
  if !missing.isEmpty then
    .error s!"roll-host.sh: missing binaries from DeploymentManifest.rollBins: {String.intercalate ", " missing}"
  else if !extra.isEmpty then
    .error s!"roll-host.sh: unlisted binaries not in DeploymentManifest.rollBins: {String.intercalate ", " extra}"
  else
    .ok ()

private def stripSqlComments (text : String) : String :=
  let kept := (text.splitOn "\n").filter (fun l => !(trimStr l).startsWith "--")
  String.intercalate "\n" kept

private def normWs (s : String) : String :=
  String.intercalate " " (((s.split (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')).toList.map (·.toString)).filter (fun w => !w.isEmpty))

private def roleVar : DbRole → String
  | .host => ":\"host_grp\""
  | .door => ":\"door_grp\""
  | .admin => ":\"admin_grp\""
  | .view => ":\"view_grp\""

private def splitStmts (text : String) : List String :=
  (((stripSqlComments text).splitOn ";").map normWs |>.filter (fun s => !s.isEmpty)).map (fun s =>
    if s.contains "\\gexec " then normWs ((s.splitOn "\\gexec ").getLast!) else s)

private def hasGrant (stmts : List String) (g : Grant) : Bool :=
  let rv := roleVar g.role
  match g.privilege with
  | .usageSchema =>
    stmts.any fun s => s.startsWith "grant usage on schema lung to " && s.contains rv
  | .executeFunction =>
    if g.object == "all functions in schema lung" then
      stmts.any fun s => s.startsWith "grant execute on all functions in schema lung to " && s.contains rv
    else
      stmts.any fun s => s.startsWith "grant execute on function " && s.contains g.object && s.contains s!" to {rv}"
  | .selectAllTables =>
    stmts.any fun s => s.startsWith "grant select on all tables in schema lung to " && s.contains rv

/-- Check `pool/sql/grants.sql` against `DeploymentManifest.grants` and its revocations. -/
def checkGrantsSql (text : String) : Except String Unit := do
  let stmts := splitStmts text
  let missingRoles := [DbRole.host, .door, .admin, .view].filter (fun r =>
    let varName := match r with | .host => "host_grp" | .door => "door_grp" | .admin => "admin_grp" | .view => "view_grp"
    !(normWs text).contains s!"\\set {varName} {r.defaultName}")
  if !missingRoles.isEmpty then
    .error s!"grants.sql: missing default role variable(s)"
  for req in [ "revoke all on schema lung from public"
             , "revoke all on all tables in schema lung from public"
             , "revoke all on all functions in schema lung from public"
             , "revoke execute on function lung.host(), lung.qcheck(text) from :\"host_grp\", :\"door_grp\"" ] do
    unless stmts.any (· == req) do
      .error s!"grants.sql: missing required revoke `{req}`"
  for g in grants do
    unless hasGrant stmts g do
      .error s!"grants.sql: missing grant ({g.object}, {g.role.defaultName}, {repr g.privilege})"
  .ok ()

/-- Extract `lung-<name>` tokens invoked as commands in `impl/Lung/ServeMain.lean` (lines containing `cmd := "lung-`). -/
def parseServeMainCmds (text : String) : List String :=
  ((text.splitOn "\n").filter (fun l => l.contains "cmd := \"lung-")).filterMap fun l =>
    match l.splitOn "cmd := \"" with
    | _ :: rest :: _ => (rest.splitOn "\"").head?
    | _ => none

def checkServeMain (text : String) : Except String Unit := do
  let cmds := parseServeMainCmds text
  if cmds.isEmpty then
    .error "ServeMain.lean: no `cmd := \"lung-...\"` invocation found (parser drift?)"
  for c in cmds do
    unless rollBins.contains c do
      .error s!"ServeMain.lean: invokes `{c}` which is not in DeploymentManifest.rollBins"
  .ok ()

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (msg : String) : IO Unit := IO.eprintln s!"[deployment-manifest] FAILED: {msg}"

  let rollText ← IO.FS.readFile "scripts/roll-host.sh"
  if let .error e := checkRollHost rollText then fail e; bad := bad + 1

  let grantsText ← IO.FS.readFile "pool/sql/grants.sql"
  if let .error e := checkGrantsSql grantsText then fail e; bad := bad + 1

  let serveText ← IO.FS.readFile "impl/Lung/ServeMain.lean"
  if let .error e := checkServeMain serveText then fail e; bad := bad + 1

  -- Mutant 1: drop lung-steward from roll-host.sh bins
  let mutRoll := rollText.replace " lung-steward" ""
  if (checkRollHost mutRoll).isOk then
    fail "mutant (omitted lung-steward from roll-host.sh) was not caught"; bad := bad + 1

  -- Mutant 2: drop lung.reap(text) from grants.sql
  let mutGrants1 := grantsText.replace ", lung.reap(text)" ""
  if (checkGrantsSql mutGrants1).isOk then
    fail "mutant (omitted lung.reap(text) from grants.sql) was not caught"; bad := bad + 1

  -- Mutant 3: drop view_grp table select grant
  let mutGrants2 := grantsText.replace "grant select on all tables in schema lung to :\"view_grp\";" ""
  if (checkGrantsSql mutGrants2).isOk then
    fail "mutant (omitted view_grp select grant from grants.sql) was not caught"; bad := bad + 1

  if bad == 0 then
    IO.println "deployment-manifest: roll-host.sh, pool/sql/grants.sql, and ServeMain.lean match LungSpec.DeploymentManifest (3 mutants caught): ok"
    return 0
  else
    return 1

end Lung.DeploymentManifestCheck
