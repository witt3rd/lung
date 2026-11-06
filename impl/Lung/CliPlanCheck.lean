import LungSpec
/-! # What a command prints, byte for byte (the plan-record design: `LungSpec.CliPlan`)

The proofs in `LungSpec.CliPlan` say a command asks for one effect and a refusal for none, and what each exit code means. They do not say the words are the ones
`CoreMain.run` printed before the plan existed. This suite writes those out the way the handler did (the interpolations, the cut of `watch` at 200 characters, the
`models` line, the grant's act list) and compares them with the spec's, and runs the plan of every command of the grammar. Test code: not part of what `lung-agent` executes. -/
namespace Lung.CliPlanCheck
open LungSpec LungSpec.Cli LungSpec.CliPlan

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[cli plan] {m}"
  let eq (what : String) (got want : Output) : IO Nat := do
    if got != want then fail s!"{what}: {repr got.out} {repr got.err} {got.exit}"; pure 1 else pure 0
  -- the words of the commands, as `CoreMain.run` printed them
  let path := "/x/a.journal"
  bad := bad + (← eq "unsigned" (verifySay path 7 none) { out := [s!"{path}: chain ok (7 records), UNSIGNED"], exit := 3 })
  bad := bad + (← eq "signed, all" (verifySay path 7 (some (7, 0))) { out := [s!"{path}: chain ok (7 records), signature ok at record 7"] })
  bad := bad + (← eq "signed, tail" (verifySay path 7 (some (5, 2))) { out := [s!"{path}: chain ok (7 records), signature ok at record 5 (2 unsigned after)"] })
  bad := bad + (← eq "retired" (retireSay "i1" true) { out := ["retired i1"] })
  bad := bad + (← eq "retire unknown" (retireSay "i1" false) { err := ["no instance i1"], exit := 1 })
  bad := bad + (← eq "stop" (stopSay "i1" none) { out := ["stop requested for i1"] })
  bad := bad + (← eq "stop refused" (stopSay "i1" (some "i1 is not running")) { err := ["i1 is not running"], exit := 1 })
  bad := bad + (← eq "limits copilot" (limitsSay "m" true "https://b" "D") { out := ["model: m (github-copilot)", "D"] })
  bad := bad + (← eq "limits base" (limitsSay "m" false "https://b" "D") { out := ["model: m (https://b)", "D"] })
  bad := bad + (← eq "import-pi" (importPiSay "p") { err := ["imported the GitHub token from pi into profile 'p' (read-only on pi's store)"] })
  bad := bad + (← eq "auth status" (authStatusSay "p" (some "L")) { out := ["profile 'p': L"] })
  bad := bad + (← eq "auth status, none" (authStatusSay "p" none) { err := ["no copilot login for profile 'p'"], exit := 1 })
  bad := bad + (← eq "resolve" (resolveSay 4) { out := ["resolved decision 4"] })
  bad := bad + (← eq "away on" (awaySay true) { out := ["away: the chief will surface only what needs you"] })
  bad := bad + (← eq "away off" (awaySay false) { out := ["back: the chief will report what happened"] })
  bad := bad + (← eq "grant" (grantSay 3 4 [.merge, .securitySensitive]) { out := ["granted merge,security for project 3, request 4"] })
  if modelLine .chief "m via openrouter (from env)" != "chief: m via openrouter (from env)" then fail "models line"; bad := bad + 1
  if (modelKinds.map (·.name)) != ["chief", "steward", "crew", "validator", "solo"] then fail "models order"; bad := bad + 1
  -- watch: an index, a tab, the entry's JSON cut at 200 characters, from the record asked
  let long : Entry := .header (String.ofList (List.replicate 400 'x'))
  let es : List Entry := [.header "a", long, .header "c"]
  let old (i : Nat) (e : Entry) : String := let line := (LungSpec.Entry.toJson e).compress; s!"{i}\t{line.take 200}"
  bad := bad + (← eq "watch" (watchSay 1 es) { out := [old 1 long, old 2 (.header "c")] })
  if (watchSay 0 es).out[1]!.length != 202 then fail "watch cuts a line at 200 characters"; bad := bad + 1
  bad := bad + (← eq "watch past the end" (watchSay 9 es) {})
  -- the plan of each command of the grammar
  let x : Ctx := { profile := none, home := some "/home/u" }
  let one (args : List String) : Plan := plan x (parse args)
  if (one []).prompt != some defaultPrompt then fail "no arguments: the default prompt"; bad := bad + 1
  if (one ["hello"]).prompt != some "hello" then fail "a prompt"; bad := bad + 1
  if (one ["--recover"]).recover != some defaultJournal then fail "recover default journal"; bad := bad + 1
  if (one ["models"]).models != some modelKinds then fail "models"; bad := bad + 1
  if (one ["limits"]).limits.isNone then fail "limits"; bad := bad + 1
  if (one ["verify-journal", "j"]).verify != some "j" then fail "verify-journal"; bad := bad + 1
  if (one ["usage", "j"]).numbers != some "j" || (one ["usage"]).numbers != some defaultJournal then fail "usage"; bad := bad + 1
  if (one ["ls"]).ls.isNone then fail "ls"; bad := bad + 1
  if (one ["--version"]).said != { out := ["lung-agent inbox-envelope/1"] } || (one ["--version"]).asks != 0 || (one ["--version"]).prompt.isSome then fail "--version"; bad := bad + 1
  if (one ["retire", "i"]).retire != some "i" then fail "retire"; bad := bad + 1
  if (one ["stop", "i", "a", "b"]).stop != some ("i", "a b") then fail "stop"; bad := bad + 1
  if (one ["watch", "i", "3"]).watch != some ("i", 3) then fail "watch"; bad := bad + 1
  if (one ["watch"]).watch != some (defaultJournal, 0) then fail "watch defaults"; bad := bad + 1
  if (one ["auth", "login"]).login != some "default" then fail "auth login, the default profile"; bad := bad + 1
  if (plan { x with profile := some "w" } (parse ["auth", "status"])).authStatus != some "w" then fail "auth status, the profile"; bad := bad + 1
  if (one ["auth", "import-pi"]).importPi != some ("default", "/home/u/.pi/agent/auth.json") then fail "auth import-pi"; bad := bad + 1
  if (plan { x with home := none } (parse ["auth", "import-pi"])).importPi != some ("default", "./.pi/agent/auth.json") then fail "auth import-pi, no home"; bad := bad + 1
  if (one ["resolve", "4", "yes"]).resolve != some (4, "yes") then fail "resolve"; bad := bad + 1
  if (one ["away", "off"]).away != some false then fail "away"; bad := bad + 1
  if (one ["grant", "3", "4", "merge,security"]).grant != some (3, 4, [.merge, .securitySensitive]) then fail "grant"; bad := bad + 1
  -- a refused line: its usage, exit 2, no effect
  for (args, u) in [(["stop"], Usage.stop), (["auth"], .auth), (["resolve", "x"], .resolve), (["away"], .away), (["grant", "1", "2", "ordinary"], .grant)] do
    let p := one args
    if p.asks != 0 || p.said != { err := [u.text], exit := 2 } then fail s!"refusal {args}"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.CliPlanCheck
