import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.JsonRead
import LungSpec.RunSpecRead
import LungSpec.WorkSpec
/-! # LungSpec.ServePlan: the supervised run's spec, composed from a claim (decision 0043, slice 5)

TODAY `pool/claim` (the supervised branch, lines 168-180: `jq -n --argjson wcmd .. --argjson msg .. --arg what "$(jq -r '.intent | sub(" WORK DISCIPLINE:.*"; "") | .[0:70]' <<<"$item")" .. '{queue:"pool", msg:$msg, ..}' > "$r/run-spec.json"`)
builds the spec that `lung-dispatch run` reads. This module STATES that spec as a pure function of the claim and of the facts the shell holds when it builds it; `Lung.ServePlanCheck`
compares it with the real `jq` program of the claim on a fixed corpus.

* `Claim`: the item and its delivery (`id`, `msg`, `gen`, `project`, `intent`, `host`). `Facts`: what the process holds (`home`, `keepRoot` = `LUNG_KEEP_RUN`, `cwd`, the lease, the beat, the clock, and the host
  profile's `orchestrate_wall_s`, a REQUIRED number here: the shell's default 21600 is the caller's).
* `keepDir`: the evidence directory: `LUNG_KEEP_RUN`, or `<home>/kept` when it is unset or empty. (The shell's `${LUNG_KEEP_RUN:-..}` treats the EMPTY string as unset: so does this, `keepDir_empty`.)
* `label`: the display label of the item, its typed `title` when it has one, else its intent up to the first occurrence of the LITERAL text ` WORK DISCIPLINE:` (a plain search for the literal text over the characters, `beforeMarker`, never a regex; `String.splitOn`'s own lemmas are too thin in this toolchain to prove a prefix, so the search is written out), cut at 70
  characters. **A label never decides anything**: it is shown to people (the summary's `what`), nothing branches on it. ONE known difference from the claim's jq: its `sub(" WORK DISCIPLINE:.*"; "")` is a regex whose `.` does
  not match a newline, so text after a newline that follows the marker survives there; here everything after the marker goes. The suite's corpus has no newline after a marker.
* `workerEnv`: the worker's environment, the claim's two variables and `TMPDIR=<profile tmp>` when the host profile names a `tmp` (decision B3 of docs/studies/claim-test-map: `pool/loop`'s export moves here; the tick's own `TMPDIR` is unchanged).
* `runSpec`: the spec itself; the worker's command is always `["lung-work","run"]`, the deadline is `(now + orchestrateWall + 600) * 1000` milliseconds.

**The scope's name** (`scopeUnitOf`, 2026-11-19): `--unit=lung-<id>-<msg>-<gen>.scope` is given to `systemd-run`, so the starter can record it (`ServeRun.recordFiles`) and the reaper stop it by name; `scopeUnitOf_injective_witness` shows two ids that would collide unescaped stay apart.

Proved: `runSpec_decodes` (for ALL claims and facts, `RunSpecRead.read` accepts the spec and reads the numbers, strings and command back), `deadline_eq`, `worker_command`, `worker_command_unbound_unchanged`, `worker_command_bound`, `scopeCommandBound_insert`, `scopeCommandBound_unit`, `workerCommand_unbound`, `workerEnv_tmp`, `workerEnv_none`, `workerEnv_tmpdir_iff`, `runSpec_tmpdir`, `carries` (id, host and project verbatim, msg and gen
as numbers), `label_length`, `label_prefix` and `keepDir_unset`, each beside a non-vacuity witness.

Not proved: that `Lean.Json.compress` and jq print a string alike (the suite compares them on the corpus), nor what `lung-dispatch run` does with the spec. -/
namespace LungSpec.ServePlan
open LeanJson.Compat

/-- The claimed item and its delivery: the item's id, the queue message and delivery generation, its project, its intent text, this host's id, and the optional database-clock timestamps (`enq`, `dbNow`) from the claim line. -/
structure Claim where
  id : String
  msg : Nat
  gen : Nat
  project : String
  intent : String
  host : String
  enq : Option Nat := none
  dbNow : Option Nat := none

/-- What the claiming process holds: its home, `LUNG_KEEP_RUN`, its working directory, the lease and beat in seconds, the clock in seconds, and the host profile's `orchestrate_wall_s`. -/
structure Facts where
  home : String
  keepRoot : Option String
  cwd : String
  lease : Nat
  beatSeconds : Nat
  nowSeconds : Nat
  orchestrateWallSeconds : Nat
  /-- The cgroup slice the worker runs in, its own transient scope (the host profile's `scope_slice`): `none` runs it as before. -/
  slice : Option String := none
  /-- The host profile's `tmp`: where the worker's scratch lives (a tmpfs `/tmp` is RAM). `none`: the worker's `TMPDIR` is its parent's, as before. -/
  tmp : Option String := none
  /-- The name of the loop's own unit (the host profile's `scope_bind_unit`): when the host also names a slice, the worker's scope is bound to it, so it is stopped when that unit stops, fails or restarts. `none`: the scope's command is exactly as before. -/
  bindUnit : Option String := none

/-- The evidence directory: `LUNG_KEEP_RUN`, or `<home>/kept` when it is unset or empty. -/
def keepDir (f : Facts) : String :=
  match f.keepRoot with
  | none => f.home ++ "/kept"
  | some k => if k = "" then f.home ++ "/kept" else k

/-- The characters before the first occurrence of the LITERAL marker ` WORK DISCIPLINE:` (a plain search for the text, never a pattern). -/
def beforeMarker : List Char → List Char
  | [] => []
  | c :: cs => if " WORK DISCIPLINE:".toList.isPrefixOf (c :: cs) then [] else c :: beforeMarker cs

/-- The label's text before it is cut: the title when there is one, else the intent up to the first ` WORK DISCIPLINE:`. -/
def labelText (intent : String) (title : Option String) : List Char :=
  match title with
  | some t => t.toList
  | none => beforeMarker intent.toList

/-- The label with its cut open (the suite's mutant cuts elsewhere); `label` is the instance that matters. -/
def labelWith (cut : Nat) (intent : String) (title : Option String) : String := String.ofList ((labelText intent title).take cut)

/-- The display label of an item: its title, else its intent before the marker, at most 70 characters. A label is for people: nothing decides on it. -/
def label (intent : String) (title : Option String) : String := labelWith 70 intent title

/-- A natural number as JSON. -/
def num (n : Nat) : Json := Json.num (JsonNumber.fromNat n)

/-- A command put in front of the worker's: the program and its arguments. -/
structure Wrapper where
  cmd : String
  args : List String

/-- A character a unit name keeps as it is: an ASCII letter or digit, `.`, `-` and `_`. -/
def unitKeep (c : Char) : Bool := c.isAlphanum || c == '.' || c == '-' || c == '_'

/-- A text as unit-name characters: a character that is not kept becomes `:` its code in decimal `:`, so no two texts give the same characters (`:` is never kept, and a code is its own digits). -/
def unitEscape : List Char → List Char
  | [] => []
  | c :: cs => (if unitKeep c then [c] else ':' :: (toString c.toNat).toList ++ [':']) ++ unitEscape cs

/-- **The name of a worker's scope** (2026-11-19), a function of the claim alone: `lung-<item id>-<message>-<delivery>.scope`. The starter gives it to `systemd-run --unit=` and records it in the run directory (`scope`), so the reaper can stop the scope by name without asking systemd which one is whose; the delivery is in the name so that a retry of the same item, started while the first attempt's scope still lingers, never collides with it (the right-most two fields are the numbers, so the id is the rest). -/
def scopeUnitOf (id : String) (msg gen : Nat) : String := "lung-" ++ String.ofList (unitEscape id.toList) ++ s!"-{msg}-{gen}.scope"

example : scopeUnitOf "item9" 9 1 = "lung-item9-9-1.scope" := by decide +kernel
example : scopeUnitOf "a.b-c_9" 7 2 = "lung-a.b-c_9-7-2.scope" := by decide +kernel
theorem scopeUnitOf_injective_witness : scopeUnitOf "x/y z" 1 1 ≠ scopeUnitOf "x:47:y:32:z" 1 1 := by decide +kernel

/-- **The worker's own scope** under the pool's slice (2026-11-17): `systemd-run --scope` registers itself in a new transient scope and then REPLACES itself with the command, so the process, its pid file and its
process group are the worker's as before. When memory pressure in the slice stays high, `systemd-oomd` kills the biggest child cgroup: with one scope per worker that is the offender and not every worker of
the host (it killed the whole pool service on a 6 GB host, 56 and 76 processes, once each in an hour). -/
def scopeWrapper (slice unit : String) : Wrapper :=
  { cmd := "systemd-run", args := ["--user", "--scope", "--quiet", "--slice=" ++ slice, "--unit=" ++ unit] }

/-- The worker's command: `lung-work run`, behind its scope (named `unit`) when the host names a slice. -/
def scopeCommand : Option String → String → Array String
  | none, _ => #["lung-work", "run"]
  | some s, n => #["systemd-run", "--user", "--scope", "--quiet", "--slice=" ++ s, "--unit=" ++ n, "lung-work", "run"]

/-- The scoped command is the wrapper's program and arguments, then the worker's (the literal above is the wrapper written out, so that proofs about it reduce). -/
theorem scopeCommand_wrapper (s n : String) : scopeCommand (some s) n = #[(scopeWrapper s n).cmd] ++ (scopeWrapper s n).args.toArray ++ #["lung-work", "run"] := by
  simp [scopeCommand, scopeWrapper]

/-- **The scope bound to the loop's unit** (2026-11-18): the scoped command with `-p BindsTo=UNIT -p After=UNIT` between the wrapper's arguments and the worker's own command. A scope lives outside the loop unit's control group, so without this a killed or restarted loop left its workers running as orphans (two ran for four hours on one host). `systemd-run --property=`/`-p` takes the assignment of `systemctl set-property` (`man systemd-run`); `BindsTo=` stops the scope when the unit stops, fails or restarts, `After=` orders it after the unit (`man systemd.unit`: use `BindsTo=` together with `After=`). The unit's name is carried verbatim. -/
def scopeCommandBound (s u n : String) : Array String :=
  #["systemd-run", "--user", "--scope", "--quiet", "--slice=" ++ s, "--unit=" ++ n, "-p", "BindsTo=" ++ u, "-p", "After=" ++ u, "lung-work", "run"]

/-- **The worker's command**: `scopeCommand`, bound to the loop's unit when the host names both a slice and a unit. A unit without a slice binds nothing (there is no scope). -/
def workerCommand (slice bindUnit : Option String) (n : String) : Array String :=
  match slice, bindUnit with
  | some s, some u => scopeCommandBound s u n
  | _, _ => scopeCommand slice n

/-- With the key absent the command is today's, for every slice. -/
theorem workerCommand_unbound (slice : Option String) (n : String) : workerCommand slice none n = scopeCommand slice n := by
  cases slice <;> rfl

/-- **With the key set (and a slice) the command is the scoped command with exactly the two properties inserted**, the worker's own command unchanged and last. -/
theorem scopeCommandBound_insert (s u n : String) :
    scopeCommandBound s u n = (scopeCommand (some s) n).extract 0 6 ++ #["-p", "BindsTo=" ++ u, "-p", "After=" ++ u] ++ (scopeCommand (some s) n).extract 6 8 ∧
    (scopeCommandBound s u n).extract 10 12 = #["lung-work", "run"] := by
  constructor <;> rfl

/-- The unit's name is carried verbatim, in both properties. -/
theorem scopeCommandBound_unit (s u n : String) : ("BindsTo=" ++ u) ∈ scopeCommandBound s u n ∧ ("After=" ++ u) ∈ scopeCommandBound s u n := by
  simp [scopeCommandBound]

/-- Non-vacuity: a unit name with a dot and a hyphen survives, and the command is the one written out. -/
example : scopeCommandBound "lung-pool.slice" "lung-pool-loop.service" "lung-i-1-1.scope" =
    #["systemd-run", "--user", "--scope", "--quiet", "--slice=lung-pool.slice", "--unit=lung-i-1-1.scope", "-p", "BindsTo=lung-pool-loop.service", "-p", "After=lung-pool-loop.service", "lung-work", "run"] := by decide +kernel

/-- The run directory of a claim: `<home>/runs/<id>`. -/
def runDir (c : Claim) (f : Facts) : String := f.home ++ "/runs/" ++ c.id

/-- **The worker's environment**: the claim's two variables, and `TMPDIR=<the profile's tmp>` when the profile names one (nothing otherwise). It is the WORKER's: the tick's own `TMPDIR` is not touched. -/
def workerEnv (c : Claim) (f : Facts) : List (String × Json) :=
  [("LUNG_CLAIM_WORKER", Json.str "1"), ("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json"))] ++
    (match f.tmp with | none => [] | some t => [("TMPDIR", Json.str t)])

/-- The supervisor's poll while it waits for its worker, in milliseconds. -/
def pollMs : Nat := 500

/-- The grace the supervisor gives a worker between TERM and KILL, in milliseconds (the re-attach's stop of an orphan gives the same). -/
def killAfterMs : Nat := 20000

/-- An optional whole number as JSON: `null` when absent, never a zero. -/
def optNum : Option Nat → Json
  | none => Json.null
  | some n => num n

/-- The spec with the deadline's slack (600 seconds) and the label's cut (70 characters) open, so the suite can state its mutants; `runSpec` is the one instance that matters. -/
def runSpecWith (slack cut : Nat) (c : Claim) (f : Facts) : Json :=
  Json.mkObj
    [("queue", Json.str "pool"), ("msg", num c.msg), ("gen", num c.gen), ("lease", num f.lease), ("beatMs", num (f.beatSeconds * 1000)),
     ("pollMs", num pollMs), ("killAfterMs", num killAfterMs), ("deadlineMs", num ((f.nowSeconds + f.orchestrateWallSeconds + slack) * 1000)),
     ("worker", Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]),
     ("base", Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith cut c.intent none)),
       ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]),
     ("summaryFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/summary.json"))]

/-- The supervised run's spec for a claim. -/
def runSpec (c : Claim) (f : Facts) : Json := runSpecWith 600 70 c f

/-! ## What is proved -/

/-- Witness inputs. -/
def sampleClaim : Claim := { id := "item-1", msg := 7, gen := 2, project := "lung", intent := "do it WORK DISCIPLINE: x", host := "h1" }

/-- Witness facts. -/
def sampleFacts : Facts := { home := "/h", keepRoot := none, cwd := "/w", lease := 120, beatSeconds := 30, nowSeconds := 1000, orchestrateWallSeconds := 21600 }

private def runSpecKeys : List String :=
  ["queue", "msg", "gen", "lease", "beatMs", "pollMs", "killAfterMs", "deadlineMs", "worker", "base", "summaryFile"]

private def workerKeys : List String :=
  ["command", "cwd", "env", "pidFile", "reportFile"]

private def baseKeys : List String :=
  ["id", "host", "project", "what", "queue", "enqAtS", "claimedAtS"]

private theorem toLean_runSpec_get (c : Claim) (f : Facts) {k : String} {v : Json}
    (hm : (k, v) ∈ [("queue", Json.str "pool"), ("msg", num c.msg), ("gen", num c.gen), ("lease", num f.lease), ("beatMs", num (f.beatSeconds * 1000)),
     ("pollMs", num pollMs), ("killAfterMs", num killAfterMs), ("deadlineMs", num ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000)),
     ("worker", Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]),
     ("base", Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
       ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]),
     ("summaryFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/summary.json"))]) :
    (JsonBridge.toLean (runSpec c f)).getObjVal? k = .ok (JsonBridge.toLean v) :=
  JsonBridge.toLean_mkObj_get _ runSpecKeys rfl (by decide) hm

private theorem toLean_worker_get (c : Claim) (f : Facts) {k : String} {v : Json}
    (hm : (k, v) ∈ [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]) :
    (JsonBridge.toLean (Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))])).getObjVal? k = .ok (JsonBridge.toLean v) :=
  JsonBridge.toLean_mkObj_get _ workerKeys rfl (by decide) hm



private theorem toLean_base_get (c : Claim) {k : String} {v : Json}
    (hm : (k, v) ∈ [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
      ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]) :
    (JsonBridge.toLean (Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
      ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)])).getObjVal? k = .ok (JsonBridge.toLean v) :=
  JsonBridge.toLean_mkObj_get _ baseKeys rfl (by decide) hm


/-- **The spec is read.** For ALL claims and facts, `RunSpecRead.read` accepts it and reads back the queue, the numbers, the worker's command and files and the summary file. -/
theorem runSpec_decodes (c : Claim) (f : Facts) :
    (RunSpecRead.read (JsonBridge.toLean (runSpec c f))).toOption.map (fun s =>
      (s.queue, s.msg, s.gen, s.lease, s.beatMs, s.pollMs, s.killAfterMs, s.deadlineMs, s.worker.command, s.worker.cwd, s.worker.pidFile, s.worker.reportFile, s.summaryFile))
    = some ("pool", c.msg, c.gen, f.lease, f.beatSeconds * 1000, 500, 20000, some ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000), workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen), f.cwd,
            runDir c f ++ "/worker.pid", keepDir f ++ "/" ++ c.id ++ "/report.json", keepDir f ++ "/" ++ c.id ++ "/summary.json") := by
  have hw := toLean_runSpec_get c f (k := "worker") (v := Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]) (by simp)
  have hbase := toLean_runSpec_get c f (k := "base") (v := Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
    ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]) (by simp)
  have hsum := toLean_runSpec_get c f (k := "summaryFile") (v := Json.str (keepDir f ++ "/" ++ c.id ++ "/summary.json")) (by simp)
  have hq := toLean_runSpec_get c f (k := "queue") (v := Json.str "pool") (by simp)
  have hmsg := toLean_runSpec_get c f (k := "msg") (v := num c.msg) (by simp)
  have hgen := toLean_runSpec_get c f (k := "gen") (v := num c.gen) (by simp)
  have hlease := toLean_runSpec_get c f (k := "lease") (v := num f.lease) (by simp)
  have hbeat := toLean_runSpec_get c f (k := "beatMs") (v := num (f.beatSeconds * 1000)) (by simp)
  have hpoll := toLean_runSpec_get c f (k := "pollMs") (v := num pollMs) (by simp)
  have hkill := toLean_runSpec_get c f (k := "killAfterMs") (v := num killAfterMs) (by simp)
  have hdl := toLean_runSpec_get c f (k := "deadlineMs") (v := num ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000)) (by simp)
  have henv := toLean_worker_get c f (k := "env") (v := Json.mkObj (workerEnv c f)) (by simp)
  have hcmd := toLean_worker_get c f (k := "command") (v := Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)) (by simp)
  have hcwd := toLean_worker_get c f (k := "cwd") (v := Json.str f.cwd) (by simp)
  have hpid := toLean_worker_get c f (k := "pidFile") (v := Json.str (runDir c f ++ "/worker.pid")) (by simp)
  have hrpt := toLean_worker_get c f (k := "reportFile") (v := Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json")) (by simp)
  have hcmdArr : (RunSpecRead.strs (JsonBridge.toLean (Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))])) "command") =
      .ok (workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)) := by
    rw [RunSpecRead.strs, RunSpecRead.req, hcmd, JsonBridge.toLean.eq_5, Array.toList_map, JsonBridge.toLeanArr_map_str]
    cases f.slice <;> cases f.bindUnit <;> simp only [workerCommand, scopeCommand, scopeCommandBound] <;> with_unfolding_all rfl
  have h1 : ("LUNG_CLAIM_FROM" < "LUNG_CLAIM_WORKER") := by decide
  have h2 : ¬ ("TMPDIR" < "LUNG_CLAIM_FROM") := by decide
  have h3 : ¬ ("TMPDIR" < "LUNG_CLAIM_WORKER") := by decide
  have h4 : "TMPDIR" ≠ "LUNG_CLAIM_FROM" := by decide
  have h5 : "TMPDIR" ≠ "LUNG_CLAIM_WORKER" := by decide
  have henvOk : ∃ envArr, RunSpecRead.envOf (JsonBridge.toLean (Json.mkObj (workerEnv c f))) = .ok envArr := by
    cases ht : f.tmp with
    | none =>
      have hp : Json.mkObj (workerEnv c f) = Json.obj ⟨[("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json")), ("LUNG_CLAIM_WORKER", Json.str "1")]⟩ := by
        simp only [workerEnv, ht, List.append_nil, Json.mkObj, SMap.ofList, List.foldl, SMap.insert, SMap.insertEntry, SMap.empty, h1, ↓reduceIte]
      rw [hp, JsonBridge.toLean.eq_6]
      simp only [JsonBridge.toLeanObj.eq_2, JsonBridge.toLeanObj.eq_1, JsonBridge.toLean.eq_4]
      exact ⟨_, by with_unfolding_all rfl⟩
    | some t =>
      have hp : Json.mkObj (workerEnv c f) = Json.obj ⟨[("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json")), ("LUNG_CLAIM_WORKER", Json.str "1"), ("TMPDIR", Json.str t)]⟩ := by
        simp only [workerEnv, ht, List.cons_append, List.nil_append, Json.mkObj, SMap.ofList, List.foldl, SMap.insert, SMap.insertEntry, SMap.empty, h1, h2, h3, h4, h5, ↓reduceIte]
      rw [hp, JsonBridge.toLean.eq_6]
      simp only [JsonBridge.toLeanObj.eq_2, JsonBridge.toLeanObj.eq_1, JsonBridge.toLean.eq_4]
      exact ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨envArr, henvOk⟩ := henvOk
  have hrw : RunSpecRead.readWorker (JsonBridge.toLean (Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))])) =
      .ok ⟨workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen), f.cwd, envArr, runDir c f ++ "/worker.pid", keepDir f ++ "/" ++ c.id ++ "/report.json"⟩ := by
    simp [RunSpecRead.readWorker, RunSpecRead.req, RunSpecRead.str, henv, henvOk, hcmdArr, hcwd, hpid, hrpt,
      JsonBridge.toLean.eq_4, Lean.Json.getStr?, bind, Except.bind, pure, Except.pure]
  simp only [RunSpecRead.read, RunSpecRead.req, RunSpecRead.str, RunSpecRead.nat, RunSpecRead.deadlineOf,
    hw, hrw, hbase, hsum, hq, hmsg, hgen, hlease, hbeat, hpoll, hkill, hdl,
    num, JsonBridge.toLean.eq_4, JsonBridge.toLean.eq_3, Lean.Json.getStr?, bind, Except.bind, pure, Except.pure, Except.toOption]
  rfl

example : (RunSpecRead.read (JsonBridge.toLean (runSpec sampleClaim sampleFacts))).toOption.isSome = true := by decide +kernel

/-- The deadline is `(now + orchestrate wall + 600) * 1000` milliseconds. -/
theorem deadline_eq (c : Claim) (f : Facts) :
    RunSpecRead.deadlineOf (JsonBridge.toLean (runSpec c f)) = some ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000) := by
  have hget := toLean_runSpec_get c f (k := "deadlineMs") (v := num ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000)) (by simp)
  rw [RunSpecRead.deadlineOf, hget]
  rw [num, JsonBridge.toLean.eq_3]
  rfl

example : RunSpecRead.deadlineOf (JsonBridge.toLean (runSpec sampleClaim sampleFacts)) = some ((1000 + 21600 + 600) * 1000) := deadline_eq _ _

/-- The worker's command is `workerCommand f.slice f.bindUnit` over the scope's name. -/
theorem worker_command (c : Claim) (f : Facts) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) = some (workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)) := by
  have hw := toLean_runSpec_get c f (k := "worker") (v := Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]) (by simp)
  have hc := toLean_worker_get c f (k := "command") (v := Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)) (by simp)
  rw [hw, Except.toOption, Option.bind_some, RunSpecRead.strs, RunSpecRead.req, hc]
  rw [JsonBridge.toLean.eq_5, Array.toList_map, JsonBridge.toLeanArr_map_str]
  cases f.slice <;> cases f.bindUnit <;> simp only [workerCommand, scopeCommand, scopeCommandBound] <;> with_unfolding_all rfl

/-- **With no slice the worker's command is exactly `["lung-work","run"]`** (today's). -/
theorem worker_command_unscoped (c : Claim) (f : Facts) (h : f.slice = none) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) = some #["lung-work", "run"] := by
  rw [worker_command, h]; rfl

/-- **With a slice the worker runs in its own scope under it**: the command is `systemd-run --user --scope --quiet --slice=S lung-work run` (with no `scope_bind_unit`). -/
theorem worker_command_scoped (c : Claim) (f : Facts) (s : String) (h : f.slice = some s) (hb : f.bindUnit = none) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) =
      some #["systemd-run", "--user", "--scope", "--quiet", "--slice=" ++ s, "--unit=" ++ scopeUnitOf c.id c.msg c.gen, "lung-work", "run"] := by
  rw [worker_command, h, hb]; rfl

example : ((JsonBridge.toLean (runSpec sampleClaim sampleFacts)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) = some #["lung-work", "run"] := worker_command_unscoped _ _ rfl

/-- **Without `scope_bind_unit` the worker's command is today's, for every input** (every claim, every facts, slice or not). -/
theorem worker_command_unbound_unchanged (c : Claim) (f : Facts) (h : f.bindUnit = none) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) = some (scopeCommand f.slice (scopeUnitOf c.id c.msg c.gen)) := by
  rw [worker_command, h, workerCommand_unbound]

/-- **With the key set (and a slice) the command is the scoped command with exactly `-p BindsTo=U -p After=U` inserted before the worker's own `lung-work run`.** -/
theorem worker_command_bound (c : Claim) (f : Facts) (s u : String) (hs : f.slice = some s) (hb : f.bindUnit = some u) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) =
      some #["systemd-run", "--user", "--scope", "--quiet", "--slice=" ++ s, "--unit=" ++ scopeUnitOf c.id c.msg c.gen, "-p", "BindsTo=" ++ u, "-p", "After=" ++ u, "lung-work", "run"] := by
  rw [worker_command, hs, hb]; rfl

/-- Non-vacuity of the bound case: a sample with a slice and a unit whose name has a dot and a hyphen. -/
example : ((JsonBridge.toLean (runSpec sampleClaim { sampleFacts with slice := some "lung-pool.slice", bindUnit := some "lung-pool-loop.service" })).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) =
    some #["systemd-run", "--user", "--scope", "--quiet", "--slice=lung-pool.slice", "--unit=lung-item-1-7-2.scope", "-p", "BindsTo=lung-pool-loop.service", "-p", "After=lung-pool-loop.service", "lung-work", "run"] :=
  worker_command_bound sampleClaim { sampleFacts with slice := some "lung-pool.slice", bindUnit := some "lung-pool-loop.service" } "lung-pool.slice" "lung-pool-loop.service" rfl rfl

/-- Non-vacuity of the unbound case: a sample with a slice and no unit is today's scoped command. -/
example : ((JsonBridge.toLean (runSpec sampleClaim { sampleFacts with slice := some "lung-pool.slice" })).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) =
    some (scopeCommand (some "lung-pool.slice") "lung-item-1-7-2.scope") := worker_command_unbound_unchanged _ _ rfl

/-- Non-vacuity of the scoped case: a sample with a slice. -/
example : ((JsonBridge.toLean (runSpec sampleClaim { sampleFacts with slice := some "lung-pool.slice" })).getObjVal? "worker").toOption.bind (fun w => (RunSpecRead.strs w "command").toOption) =
    some #["systemd-run", "--user", "--scope", "--quiet", "--slice=lung-pool.slice", "--unit=lung-item-1-7-2.scope", "lung-work", "run"] := by
  rw [worker_command_scoped sampleClaim { sampleFacts with slice := some "lung-pool.slice" } "lung-pool.slice" rfl rfl]; decide

/-- **The worker's `TMPDIR` is a function of the host profile**: with `tmp := some t` the worker's environment is the claim's two variables and `TMPDIR=t`, `t` carried verbatim. -/
theorem workerEnv_tmp (c : Claim) (f : Facts) (t : String) (h : f.tmp = some t) :
    workerEnv c f = [("LUNG_CLAIM_WORKER", Json.str "1"), ("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json")), ("TMPDIR", Json.str t)] := by
  simp [workerEnv, h]

/-- **No `tmp` in the profile adds no variable**: the environment is exactly today's two. -/
theorem workerEnv_none (c : Claim) (f : Facts) (h : f.tmp = none) :
    workerEnv c f = [("LUNG_CLAIM_WORKER", Json.str "1"), ("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json"))] := by
  simp [workerEnv, h]

/-- Only a profile `tmp` adds a variable: whatever the facts, `TMPDIR` is in the environment exactly when `tmp` is named. -/
theorem workerEnv_tmpdir_iff (c : Claim) (f : Facts) : (workerEnv c f).any (fun p => p.1 == "TMPDIR") = f.tmp.isSome := by
  cases h : f.tmp <;> simp [workerEnv, h]

/-- Non-vacuity: a profile with a `tmp` gives `TMPDIR`, one without gives no such variable. -/
example : (workerEnv sampleClaim { sampleFacts with tmp := some "/dev/shm/lung" }).map (·.1) = ["LUNG_CLAIM_WORKER", "LUNG_CLAIM_FROM", "TMPDIR"] := by decide +kernel
example : (workerEnv sampleClaim sampleFacts).map (·.1) = ["LUNG_CLAIM_WORKER", "LUNG_CLAIM_FROM"] := by decide +kernel
example : workerEnv sampleClaim { sampleFacts with tmp := some "/t" } = [("LUNG_CLAIM_WORKER", Json.str "1"), ("LUNG_CLAIM_FROM", Json.str "/h/runs/item-1/claimed.json"), ("TMPDIR", Json.str "/t")] :=
  workerEnv_tmp _ _ _ rfl

/-- **The spec carries it**: the worker's `env` member `TMPDIR` of the spec is the profile's `tmp` verbatim, and is absent when the profile names none. -/
theorem runSpec_tmpdir (c : Claim) (f : Facts) :
    ((runSpec c f).getObjVal? "worker").toOption.bind (fun w => (w.getObjVal? "env").toOption.bind (fun e => (e.getObjVal? "TMPDIR").toOption))
      = f.tmp.map Json.str := by
  have hw := Records.mkObj_get [("queue", Json.str "pool"), ("msg", num c.msg), ("gen", num c.gen), ("lease", num f.lease), ("beatMs", num (f.beatSeconds * 1000)),
     ("pollMs", num pollMs), ("killAfterMs", num killAfterMs), ("deadlineMs", num ((f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000)),
     ("worker", Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]),
     ("base", Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
       ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]),
     ("summaryFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/summary.json"))] runSpecKeys rfl (by decide) (k := "worker") (v := Json.mkObj
        [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))]) (by simp)
  have he := Records.mkObj_get [("command", Json.arr ((workerCommand f.slice f.bindUnit (scopeUnitOf c.id c.msg c.gen)).map Json.str)), ("cwd", Json.str f.cwd),
         ("env", Json.mkObj (workerEnv c f)),
         ("pidFile", Json.str (runDir c f ++ "/worker.pid")), ("reportFile", Json.str (keepDir f ++ "/" ++ c.id ++ "/report.json"))] workerKeys rfl (by decide) (k := "env") (v := Json.mkObj (workerEnv c f)) (by simp)
  change ((runSpec c f).getObjVal? "worker").toOption.bind (fun w => (w.getObjVal? "env").toOption.bind (fun e => (e.getObjVal? "TMPDIR").toOption)) = _
  rw [show (runSpec c f).getObjVal? "worker" = _ from hw, Except.toOption, Option.bind_some]
  rw [he, Except.toOption, Option.bind_some]
  cases ht : f.tmp with
  | none =>
    have h1 : ("LUNG_CLAIM_FROM" < "LUNG_CLAIM_WORKER") := by decide
    have hp : Json.mkObj (workerEnv c f) = Json.obj ⟨[("LUNG_CLAIM_FROM", Json.str (runDir c f ++ "/claimed.json")), ("LUNG_CLAIM_WORKER", Json.str "1")]⟩ := by
      simp only [workerEnv, ht, List.append_nil, Json.mkObj, SMap.ofList, List.foldl, SMap.insert, SMap.insertEntry, SMap.empty, h1, ↓reduceIte]
    rw [hp]
    simp [Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, throw, throwThe, MonadExceptOf.throw]
  | some t =>
    have htmp := Records.mkObj_get (workerEnv c f) ["LUNG_CLAIM_WORKER", "LUNG_CLAIM_FROM", "TMPDIR"]
      (by simp [workerEnv, ht]) (by decide) (k := "TMPDIR") (v := Json.str t) (by simp [workerEnv, ht])
    rw [htmp]; rfl

example : ((runSpec sampleClaim { sampleFacts with tmp := some "/t" }).getObjVal? "worker").toOption.bind (fun w => (w.getObjVal? "env").toOption.bind (fun e => (e.getObjVal? "TMPDIR").toOption))
    = some (Json.str "/t") := runSpec_tmpdir _ _
example : ((runSpec sampleClaim sampleFacts).getObjVal? "worker").toOption.bind (fun w => (w.getObjVal? "env").toOption.bind (fun e => (e.getObjVal? "TMPDIR").toOption)) = none :=
  runSpec_tmpdir _ _

/-- The item's id, host and project are carried verbatim, and the message and generation as numbers. -/
theorem carries (c : Claim) (f : Facts) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "base").toOption.map (fun b => (RunSpecRead.str b "id" |>.toOption, RunSpecRead.str b "host" |>.toOption, RunSpecRead.str b "project" |>.toOption))
      = some (some c.id, some c.host, some c.project) ∧
    RunSpecRead.nat (JsonBridge.toLean (runSpec c f)) "msg" = .ok c.msg ∧ RunSpecRead.nat (JsonBridge.toLean (runSpec c f)) "gen" = .ok c.gen := by
  have hb := toLean_runSpec_get c f (k := "base") (v := Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
    ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]) (by simp)
  have hm := toLean_runSpec_get c f (k := "msg") (v := num c.msg) (by simp)
  have hg := toLean_runSpec_get c f (k := "gen") (v := num c.gen) (by simp)
  have hid := toLean_base_get c (k := "id") (v := Json.str c.id) (by simp)
  have hho := toLean_base_get c (k := "host") (v := Json.str c.host) (by simp)
  have hpr := toLean_base_get c (k := "project") (v := Json.str c.project) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hb, Except.toOption, Option.map_some]
    simp [RunSpecRead.str, RunSpecRead.req, hid, hho, hpr, JsonBridge.toLean.eq_4, Lean.Json.getStr?, bind, Except.bind, pure, Except.pure, Except.toOption]
  · rw [RunSpecRead.nat, RunSpecRead.req, hm, num, JsonBridge.toLean.eq_3]; rfl
  · rw [RunSpecRead.nat, RunSpecRead.req, hg, num, JsonBridge.toLean.eq_3]; rfl

/-- **The spec's `base` carries `queue`, `enqAtS` and `claimedAtS`**: `null` when absent, never a zero. -/
theorem base_times (c : Claim) (f : Facts) :
    ((JsonBridge.toLean (runSpec c f)).getObjVal? "base").toOption.map (fun b =>
      (b.getObjVal? "queue" |>.toOption, b.getObjVal? "enqAtS" |>.toOption, b.getObjVal? "claimedAtS" |>.toOption))
      = some (some (JsonBridge.toLean (Json.str "pool")), some (JsonBridge.toLean (optNum c.enq)), some (JsonBridge.toLean (optNum c.dbNow))) := by
  have hb := toLean_runSpec_get c f (k := "base") (v := Json.mkObj [("id", Json.str c.id), ("host", Json.str c.host), ("project", Json.str c.project), ("what", Json.str (labelWith 70 c.intent none)),
    ("queue", Json.str "pool"), ("enqAtS", optNum c.enq), ("claimedAtS", optNum c.dbNow)]) (by simp)
  have hq := toLean_base_get c (k := "queue") (v := Json.str "pool") (by simp)
  have he := toLean_base_get c (k := "enqAtS") (v := optNum c.enq) (by simp)
  have hc := toLean_base_get c (k := "claimedAtS") (v := optNum c.dbNow) (by simp)
  rw [hb, Except.toOption, Option.map_some, hq, he, hc]
  rfl

example : ((JsonBridge.toLean (runSpec { sampleClaim with enq := some 1000, dbNow := some 2000 } sampleFacts)).getObjVal? "base").toOption.map (fun b =>
    (b.getObjVal? "queue" |>.toOption, b.getObjVal? "enqAtS" |>.toOption, b.getObjVal? "claimedAtS" |>.toOption))
    = some (some (Lean.Json.str "pool"), some (Lean.Json.num 1000), some (Lean.Json.num 2000)) := by
  have h := base_times { sampleClaim with enq := some 1000, dbNow := some 2000 } sampleFacts
  simpa [optNum, num, JsonBridge.toLean.eq_4, JsonBridge.toLean.eq_3, JsonBridge.numToLean, JsonNumber.fromNat,
    show (Lean.Json.num 1000 : Lean.Json) = Lean.Json.num { mantissa := 1000, exponent := 0 } from rfl,
    show (Lean.Json.num 2000 : Lean.Json) = Lean.Json.num { mantissa := 2000, exponent := 0 } from rfl] using h

example : ((JsonBridge.toLean (runSpec sampleClaim sampleFacts)).getObjVal? "base").toOption.map (fun b =>
    (b.getObjVal? "queue" |>.toOption, b.getObjVal? "enqAtS" |>.toOption, b.getObjVal? "claimedAtS" |>.toOption))
    = some (some (Lean.Json.str "pool"), some Lean.Json.null, some Lean.Json.null) := by
  have h := base_times sampleClaim sampleFacts
  simpa [sampleClaim, optNum, JsonBridge.toLean.eq_4, JsonBridge.toLean.eq_1] using h

example : RunSpecRead.nat (JsonBridge.toLean (runSpec sampleClaim sampleFacts)) "msg" = .ok 7 := (carries sampleClaim sampleFacts).2.1

/-- A label is at most 70 characters, a title's too. -/
theorem label_length (intent : String) (title : Option String) : (label intent title).length ≤ 70 := by
  simp only [label, labelWith, String.length_ofList, List.length_take]
  omega

example : (label (String.ofList (List.replicate 100 'x')) none).length = 70 := by decide +kernel

/-- Without a title the label is a prefix of the intent. -/
theorem label_prefix (intent : String) : (label intent none).toList <+: intent.toList := by
  have h : ∀ l : List Char, beforeMarker l <+: l := by
    intro l
    induction l with
    | nil => simp [beforeMarker]
    | cons c cs ih =>
      unfold beforeMarker
      split
      · exact List.nil_prefix
      · exact List.prefix_cons_inj c |>.mpr ih
  simp only [label, labelWith, labelText, String.toList_ofList]
  exact (List.take_prefix _ _).trans (h _)

example : (label "do it WORK DISCIPLINE: x" none) = "do it" := by decide +kernel

/-- An unset `LUNG_KEEP_RUN` gives `<home>/kept`. -/
theorem keepDir_unset (f : Facts) (h : f.keepRoot = none) : keepDir f = f.home ++ "/kept" := by
  simp [keepDir, h]

example : keepDir sampleFacts = "/h/kept" := keepDir_unset _ rfl
example : keepDir { sampleFacts with keepRoot := some "/k" } = "/k" := by decide +kernel

/-- An empty `LUNG_KEEP_RUN` is unset too, as the shell's `${..:-..}` has it. -/
theorem keepDir_empty (f : Facts) (h : f.keepRoot = some "") : keepDir f = f.home ++ "/kept" := by
  simp [keepDir, h]

example : keepDir { sampleFacts with keepRoot := some "" } = "/h/kept" := keepDir_empty _ rfl

end LungSpec.ServePlan
