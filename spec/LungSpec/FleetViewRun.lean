import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.FleetProject
import LungSpec.QueueCli
import LungSpec.QueueConn
import LungSpec.WorkRun
import LungSpec.ServeRun
/-! # LungSpec.FleetViewRun: `lung-queue fleet-view TENANT` as a program the interpreter only performs

The console's view of the live pool (`LungSpec.FleetProject.view`) as ONE canonical JSON document on standard output:
`{"tenant": T, "sections": {"portfolio": [{"key":K,"row":R},...], "workers": [...], "alerts": [...], "queue": [...], "trend": [...], "digest": [...]}}`, amounts as exact integers (`FleetView.num`: a `Nat`, never a float). The boundary
(`Lung.PoolQueue`) reads the host profile file, the charters' files, the queue's snapshot and outcomes and the clock, and prints; every branch, count and comparison is HERE. Nothing here names a host, a project, a person or a service.

* THE TREND BUCKET is the host profile's `fleet_bucket_seconds` (`bucketOf`): a typed field read by a specified reader. Absent (or null) is a refusal that says the key is missing; a value that is not a positive whole number is a refusal that names the key. There is no default number of ours.
* THE ALERTS' TWO KEYS (`retryKindsOf`, `windowOf`), typed profile fields, each optional: `fleet_auto_retry_kinds` (a list of strings: the block kinds the block watcher retries by itself; ABSENT or null MEANS THE EMPTY LIST, so no block is excused as auto-retried; anything that is not a list of strings is a refusal naming the key)
  and `fleet_alert_window_seconds` (a whole number of seconds; ABSENT or null MEANS NO WINDOW, so every unresolved block is an alert; a value that is not a whole number is a refusal naming the key). What an alert IS is `FleetProject.needsPerson`.
* A WORKER'S ACTIVITY (`activityPaths`, `activityOf`): the files of a claimed item's run record (`<home>/runs/<id>/scratch` and `branch`, written by `lung-work`) say where its journal is (`WorkRun.journalPath scratch (taskIdOf branch)`; with no `branch` file the task id is the item's); the I/O reads the modification time (seconds since the epoch) of the journal's `.beat` file and of the journal,
  and the LATEST that can be read is the worker's last recorded activity; with no readable file there is none (`FleetProject.workerOf` then says `idle_seconds` null: never invented). The specification subtracts it from `now`.
* THE CHARTERS are the `*.json` files of a directory (`chartersDirOf`: the operator's `LUNG_CHARTERS_DIR`, else `docs/charters`), read in name order, each by `Charter.decode`; a file that cannot be read, is not JSON, does not decode, or repeats another's project is a refusal (`chartersOf`): nothing is skipped.
* THE ROWS are read by `FleetProject.liveOf` and `finishedOf` line by line (`FleetProject.viewOfLines`): the rows they accept make the sections EXACTLY as if the refused rows were absent, and each refused row is one `unreadableRow` alert (its reason carried as data), never skipped silently, never defaulted, and never the end of the view. A landed outcome without a sha is a landed row with a null `landed_sha`.
* THE DOCUMENT (`document`): each section is sorted by key (`sortSec`), so the same pool gives the same bytes whatever order the store listed the rows in; a section's keys stay distinct.
* THE PROGRAM (`run`): the environment (the profile's path, the charters' directory), the profile, then the charters, then the store (snapshot, then outcomes), then the clock; the first failure of the I/O (a profile key, a charter file, the store) ends the run with its exit code (2 a refusal, 3 an unreachable store) and one line on stderr, and nothing is printed; a ROW that cannot be read never does (below).

Proved (each beside a non-vacuity witness): `sortSec_perm`, `sortSec_nodupKeys`, `sortSec_sorted` (the order is by key and loses and adds no row), `sectionJson_size` (one object per row); `bucketOf_missing`, `bucketOf_zero` and `bucketOf_ok`
(absent is a refusal naming the key, zero is refused, a positive whole number is read); `chartersDirOf_env` and `chartersDirOf_none`; `chartersOf_nil`, `chartersOf_unreadable` (a `*.json` file that cannot be read is refused) and `chartersOf_ignores_other` (a file that is not `*.json` is not read);
`viewOf_nil` (no rows, the view of no rows; the refusal theorems are `FleetProject`'s: `viewBad_rows`, `viewBad_alerts`, `viewOfParsed_refusal_irrelevant`, `viewOfParsed_alerts_nodupKeys`, and the binary's test prints a document with a malformed row); `run_no_bucket` (`run` is `runWith` that prints the document: `fleet-publish` sends it instead, `LungSpec.FleetPublish`; a profile without the key refuses with exit 2, one line on stderr, and neither reads the store nor prints). -/
namespace LungSpec.FleetViewRun
open LeanJson.Compat LungSpec.FleetView

/-! ## The trend bucket: a typed profile field -/

/-- The host profile's key for the trend bucket, in seconds. -/
def bucketKey : String := "fleet_bucket_seconds"

/-- The refusal for an absent key: it says the key is missing. -/
def missingText : String := s!"lung-queue: fleet-view: the host profile has no `{bucketKey}` (the trend bucket, in seconds): the key is missing; set it in the host profile (there is no default)"

/-- The refusal for a value that is not a positive whole number. -/
def badBucketText : String := s!"lung-queue: fleet-view: the host profile's `{bucketKey}` is not a positive whole number of seconds"

/-- The trend bucket from the host profile: absent or null is a refusal (the key is missing), a whole number above zero is the bucket, anything else is refused naming the key. -/
def bucketOf (prof : Json) : Except String Nat :=
  match prof.getObjVal? bucketKey with
  | .error _ => .error missingText
  | .ok .null => .error missingText
  | .ok v =>
    match v.getNat? with
    | .ok 0 => .error badBucketText
    | .ok n => .ok n
    | .error _ => .error badBucketText

theorem bucketOf_missing (prof : Json) (e : String) (h : prof.getObjVal? bucketKey = .error e) : bucketOf prof = .error missingText := by
  simp [bucketOf, h]

theorem bucketOf_zero : bucketOf (Json.mkObj [(bucketKey, Json.num 0)]) = .error badBucketText := by decide +kernel

theorem bucketOf_ok : bucketOf (Json.mkObj [(bucketKey, Json.num 3600)]) = .ok 3600 := by decide +kernel

/-- Non-vacuity of `bucketOf_missing`: the empty profile lacks the key. -/
example : bucketOf (Json.mkObj []) = .error missingText := by decide +kernel
example : bucketOf (Json.mkObj [(bucketKey, Json.str "x")]) = .error badBucketText := by decide +kernel
example : bucketOf Json.null = .error missingText := by decide +kernel

/-! ## The alerts' keys -/

/-- The profile key of the kinds the system retries by itself. -/
def retryKindsKey : String := "fleet_auto_retry_kinds"

/-- The profile key of the alert window, in seconds. -/
def windowKey : String := "fleet_alert_window_seconds"

def badRetryKindsText : String := s!"lung-queue: fleet-view: the host profile's `{retryKindsKey}` is not a list of texts"
def badWindowText : String := s!"lung-queue: fleet-view: the host profile's `{windowKey}` is not a whole number of seconds"

/-- The auto-retry kinds: absent or null is the EMPTY list; a list of strings is read; anything else is refused naming the key. -/
def retryKindsOf (prof : Json) : Except String (List String) :=
  match prof.getObjVal? retryKindsKey with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr a) => a.toList.mapM fun j => match j with | .str t => .ok t | _ => .error badRetryKindsText
  | .ok _ => .error badRetryKindsText

/-- The alert window: absent or null is NO window; a whole number is the window; anything else is refused naming the key. -/
def windowOf (prof : Json) : Except String (Option Nat) :=
  match prof.getObjVal? windowKey with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error badWindowText

theorem retryKindsOf_absent : retryKindsOf (Json.mkObj []) = .ok [] := by decide +kernel
theorem retryKindsOf_list : retryKindsOf (Json.mkObj [(retryKindsKey, Json.arr #[Json.str "runFailed", Json.str "noAccess"])]) = .ok ["runFailed", "noAccess"] := by decide +kernel
theorem retryKindsOf_bad : retryKindsOf (Json.mkObj [(retryKindsKey, Json.str "x")]) = .error badRetryKindsText := by decide +kernel
theorem retryKindsOf_bad_item : retryKindsOf (Json.mkObj [(retryKindsKey, Json.arr #[Json.num 1])]) = .error badRetryKindsText := by decide +kernel
theorem windowOf_absent : windowOf (Json.mkObj []) = .ok none := by decide +kernel
theorem windowOf_ok : windowOf (Json.mkObj [(windowKey, Json.num 86400)]) = .ok (some 86400) := by decide +kernel
theorem windowOf_bad : windowOf (Json.mkObj [(windowKey, Json.str "x")]) = .error badWindowText := by decide +kernel
theorem windowOf_fraction : windowOf (Json.mkObj [(windowKey, Json.num ⟨15, 1⟩)]) = .error badWindowText := by decide +kernel

/-! ## A worker's activity -/

/-- The files whose modification times say when the worker of an item last did something: its journal's `.beat` and the journal itself, from the run record's `scratch` and `branch` texts (none without a scratch). -/
def activityPaths (id : String) (scratch branch : Option String) : List String :=
  match (QueueCli.nonEmpty scratch) with
  | none => []
  | some sc =>
    let tid := match QueueCli.nonEmpty branch with | some b => WorkRun.taskIdOf b | none => id
    let j := WorkRun.journalPath sc tid
    [j ++ ".beat", j]

/-- The line of a one-line record file: its text without the surrounding blanks. -/
def lineOf (t : Option String) : Option String := t.map fun x => x.trimAscii.toString

/-- The last activity: the latest of the modification times that could be read; none when none could. -/
def lastOf (ts : List (Option Nat)) : Option Nat := (ts.filterMap id).max?

theorem lastOf_nil : lastOf [] = none := rfl
theorem lastOf_unreadable (n : Nat) : lastOf (List.replicate n none) = none := by simp [lastOf]
theorem lastOf_single (t : Nat) : lastOf [some t] = some t := rfl
theorem lastOf_latest (a b : Nat) : lastOf [some a, none, some b] = some (max a b) := by
  simp [lastOf, List.max?, List.foldl]

example : activityPaths "w" none none = [] := by decide +kernel
example : activityPaths "w" (some "/s") (some "agent/w-2") = ["/s/journals/task-w-2.journal.beat", "/s/journals/task-w-2.journal"] := by decide +kernel
example : activityPaths "w" (some "/s") none = ["/s/journals/task-w.journal.beat", "/s/journals/task-w.journal"] := by decide +kernel
example : activityPaths "w" (some "") (some "agent/w") = [] := by decide +kernel
example : lastOf [some 5, none, some 9] = some 9 := by decide +kernel

/-! ## The charters -/

/-- The directory of the charters: the operator's, else the repository's own. -/
def chartersDirOf (env : Option String) : String := (QueueCli.nonEmpty env).getD "docs/charters"

theorem chartersDirOf_env (d : String) (h : d ≠ "") : chartersDirOf (some d) = d := by
  simp [chartersDirOf, QueueCli.nonEmpty, Option.filter, h]

theorem chartersDirOf_none : chartersDirOf none = "docs/charters" := rfl

/-- A charter file is a name ending `.json`. -/
def isCharterFile (name : String) : Bool := name.endsWith ".json"

/-- One charter file: its text (none: it could not be read), parsed and decoded, or the refusal naming the file. -/
def readCharter : String × Option String → Except String Charter.Charter
  | (n, none) => .error s!"lung-queue: fleet-view: the charter file {n} cannot be read"
  | (n, some t) =>
    match Json.parse t with
    | .error e => .error s!"lung-queue: fleet-view: the charter file {n} is not JSON: {e}"
    | .ok j =>
      match Charter.decode j with
      | .error r => .error s!"lung-queue: fleet-view: the charter file {n} does not decode: {repr r}"
      | .ok c => .ok c

/-- The charters of a directory's entries (name, and its text when readable): the `*.json` ones in name order, each decoded; a project named by two files is refused. -/
def chartersOf (files : List (String × Option String)) : Except String (List Charter.Charter) :=
  match ((files.filter fun f => isCharterFile f.1).mergeSort (fun a b => decide (a.1 ≤ b.1))).mapM readCharter with
  | .error e => .error e
  | .ok cs =>
    match Charter.firstDup (cs.map (·.project)) with
    | some p => .error s!"lung-queue: fleet-view: the project {p} is named by two charter files"
    | none => .ok cs

theorem chartersOf_nil : chartersOf [] = .ok [] := by
  simp [chartersOf]
  rfl

theorem chartersOf_unreadable (n : String) (h : isCharterFile n = true) : chartersOf [(n, none)] = .error s!"lung-queue: fleet-view: the charter file {n} cannot be read" := by
  simp [chartersOf, h, List.mapM, readCharter, List.mapM.loop]
  rfl

theorem chartersOf_ignores_other (n : String) (t : Option String) (h : isCharterFile n = false) : chartersOf [(n, t)] = .ok [] := by
  simp [chartersOf, h, List.mapM, List.mapM.loop]
  rfl

/-- Non-vacuity: `x.json` is a charter file, `x.txt` is not. -/
example : isCharterFile "x.json" = true ∧ isCharterFile "x.txt" = false := by decide +kernel

/-! ## The rows -/

/-- The view of the store's lines (`FleetProject.viewOfLines`): the rows the typed readers accept make the sections, and each row they refuse is one `unreadableRow` alert; a row never refuses the view. -/
def viewOf (ex : FleetProject.Extras) (tenant : String) (now bucket : Nat) (snap outs : List String) (cs : List Charter.Charter) : FleetProject.View :=
  FleetProject.viewOfLines ex tenant now bucket snap outs cs

/-- No rows, no refused rows: the view of nothing is the view of no rows. -/
theorem viewOf_nil (ex : FleetProject.Extras) (t : String) (n b : Nat) (c : List Charter.Charter) : viewOf ex t n b [] [] c = FleetProject.view ex t n b [] [] c :=
  FleetProject.viewBad_nil t n b [] [] c

/-! ## The document -/

/-- A section in key order. -/
def sortSec (s : Section) : Section := s.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem sortSec_perm (s : Section) : (sortSec s).Perm s := List.mergeSort_perm s _

theorem sortSec_nodupKeys (s : Section) (h : nodupKeys s) : nodupKeys (sortSec s) := by
  unfold nodupKeys at *
  exact ((sortSec_perm s).map Prod.fst).nodup_iff.2 h

theorem sortSec_sorted (s : Section) : (sortSec s).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := List.pairwise_mergeSort (le := fun a b : String × Lean.Json => decide (a.1 ≤ b.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact String.le_trans hab hbc)
    (fun a b => by simpa using String.le_total a.1 b.1) s
  exact h.imp (fun hab => by simpa using hab)

/-- Non-vacuity of the sort lemmas: a section with two keys. -/
example : nodupKeys [("a", Lean.Json.null), ("b", Lean.Json.null)] := by decide

/-- A section as the document shows it: one `{"key":K,"row":R}` per row, in key order. -/
def sectionJson (s : Section) : Json :=
  Json.arr ((sortSec s).map fun p => Json.mkObj [("key", Json.str p.1), ("row", JsonBridge.ofLean p.2)]).toArray

theorem sectionJson_size (s : Section) : ∃ a, sectionJson s = Json.arr a ∧ a.size = s.length := by
  refine ⟨_, rfl, ?_⟩
  simp [(sortSec_perm s).length_eq]

/-- The document of a view. -/
def document (v : FleetProject.View) : Json :=
  Json.mkObj [("tenant", Json.str v.tenant),
    ("sections", Json.mkObj [("portfolio", sectionJson v.portfolio), ("workers", sectionJson v.workers), ("alerts", sectionJson v.alerts),
      ("queue", sectionJson v.queue), ("trend", sectionJson v.trend), ("digest", sectionJson v.digest)])]

/-- The text the tool prints: the document, compact (the object keys are in the order of Lean's `Json` object, which is by key). -/
def render (v : FleetProject.View) : String := (document v).compress

/-- Non-vacuity of `sectionJson_size`: the empty view has six empty sections. -/
example : sectionJson [] = Json.arr #[] := by simp [sectionJson, sortSec]

/-! ## The program -/

/-- What the program asks of the world: each a call against the host profile file, the charters' directory, the store or the clock. -/
structure Ports (m : Type → Type) where
  /-- An environment variable (none: unset). -/
  env : String → m (Option String)
  /-- A file's text (none: it cannot be read). -/
  readFile : String → m (Option String)
  /-- The names in a directory (none: it cannot be read). -/
  listDir : String → m (Option (List String))
  snapshot : m (Except QueueCli.Err (List String))
  outcomes : m (Except QueueCli.Err (List String))
  /-- A file's modification time in seconds since the epoch, as the file system gives it (none: it cannot be read; a time before the epoch is read as 0). -/
  mtime : String → m (Option Int)
  /-- Milliseconds since the Unix epoch. -/
  nowMs : m Nat
  out : String → m Unit
  errLine : String → m Unit

/-- The refusal of an unreadable charters directory. -/
def noDirText (d : String) : String := s!"lung-queue: fleet-view: the charters directory {d} cannot be read (LUNG_CHARTERS_DIR names another)"

/-- `lung-queue fleet-view TENANT`: the profile's bucket, the charters, the snapshot, the outcomes, the clock; then the view, printed once. The first failure ends the run with one line on stderr and nothing printed. -/
def runWith {m : Type → Type} [Monad m] (p : Ports m) (tenant : String) (k : String → m Nat) : m Nat := do
  let home := ServeRun.homeOf (QueueCli.nonEmpty (← p.env "LUNG_HOME")) (← p.env "HOME")
  let prof ← p.readFile (QueueConn.profilePathOf (← p.env "LUNG_HOST_PROFILE") home)
  let profJ := JsonBridge.ofLean (QueueConn.profileJson (prof.getD ""))
  match bucketOf profJ with
  | .error w => do p.errLine w; pure QueueCli.exitRefused
  | .ok bucket =>
  match retryKindsOf profJ, windowOf profJ with
  | .error w, _ => do p.errLine w; pure QueueCli.exitRefused
  | _, .error w => do p.errLine w; pure QueueCli.exitRefused
  | .ok kinds, .ok window =>
    let dir := chartersDirOf (← p.env "LUNG_CHARTERS_DIR")
    match ← p.listDir dir with
    | none => do p.errLine (noDirText dir); pure QueueCli.exitRefused
    | some names =>
      let files ← (names.filter isCharterFile).mapM fun n => do pure (n, ← p.readFile (dir ++ "/" ++ n))
      match chartersOf files with
      | .error w => do p.errLine w; pure QueueCli.exitRefused
      | .ok cs =>
        match ← p.snapshot with
        | .error e => do p.errLine e.message; pure e.exit
        | .ok snap =>
          match ← p.outcomes with
          | .error e => do p.errLine e.message; pure e.exit
          | .ok outs =>
            let ms ← p.nowMs
            let activity ← (FleetProject.claimedOfLines snap outs).mapM fun id => do
              let rec_ := ServeRun.recordDir home id
              let scratch := lineOf (← p.readFile (rec_ ++ "/scratch"))
              let branch := lineOf (← p.readFile (rec_ ++ "/branch"))
              let ts ← (activityPaths id scratch branch).mapM fun f => do pure ((← p.mtime f).map Int.toNat)
              pure ((lastOf ts).map fun t => (id, t))
            k (render (viewOf { retryKinds := kinds, window, activity := activity.filterMap id } tenant (ms / 1000) bucket snap outs cs))

/-- `lung-queue fleet-view TENANT`: `runWith` that prints the document once and exits 0. -/
def run {m : Type → Type} [Monad m] (p : Ports m) (tenant : String) : m Nat :=
  runWith p tenant fun doc => do p.out doc; pure QueueCli.exitOk

/-- What a run did, for the theorems. -/
inductive Seen where
  | env (name : String) | readFile (path : String) | listDir (dir : String) | snapshot | outcomes | now | out (text : String) | errLine (text : String)
  deriving DecidableEq, Repr

/-- The ports of a fixed world, recording each call. -/
def tracePorts (prof : String) (names : Option (List String)) (snap outs : Except QueueCli.Err (List String)) (ms : Nat) : Ports (StateM (List Seen)) where
  env k := do modify (· ++ [.env k]); pure (if k = "LUNG_HOST_PROFILE" then some "host.json" else if k = "LUNG_HOME" then some "/h" else none)
  readFile f := do modify (· ++ [.readFile f]); pure (if f = "host.json" then some prof else none)
  listDir d := do modify (· ++ [.listDir d]); pure names
  snapshot := do modify (· ++ [.snapshot]); pure snap
  outcomes := do modify (· ++ [.outcomes]); pure outs
  mtime _ := pure none
  nowMs := do modify (· ++ [.now]); pure ms
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- A profile without the key: exit 2, ONE line on stderr (the missing key), the store never read, nothing printed. -/
theorem run_no_bucket (prof : String) (names snap outs ms tenant)
    (h : bucketOf (JsonBridge.ofLean (QueueConn.profileJson prof)) = .error missingText) :
    (run (tracePorts prof names snap outs ms) tenant).run [] = (QueueCli.exitRefused, [.env "LUNG_HOME", .env "HOME", .env "LUNG_HOST_PROFILE", .readFile "host.json", .errLine missingText]) := by
  have hp : ∀ home, QueueConn.profilePathOf (some "host.json") home = "host.json" := fun home => QueueConn.profilePathOf_env _ _ (by decide)
  simp [run, runWith, tracePorts, h, hp, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Non-vacuity of `run_no_bucket`: a profile object without the key has no bucket. -/
example : bucketOf (Json.mkObj [("id", Json.str "h")]) = .error missingText := by decide +kernel

end LungSpec.FleetViewRun
