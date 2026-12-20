module

public import LeanJson.Compat

/-! # QueueCli: what `lung-queue` decides, as typed data

`impl/Lung/PoolQueue.lean` is a boundary: it starts `psql` and moves bytes. What it used to decide inline is here, pure and proved: the command line read as a typed command (or a refusal), the failure kind and the exit code each answer of the
store maps to (by psql's EXIT CODE, never by its words), and the reading of each answer (the one-boolean verbs, the message id, the claim's row). The handler calls these and performs what they return; the bytes it prints and the exit
codes it returns are the shell implementation's (`pool/lung-q`), unchanged.

Exit codes (`exitOk`, `exitNo`, `exitUnreachable`, `exitRefused`): 0 answered, 10 a typed no (an id sent before, nothing to claim, a refused renewal or finish), 3 the database is unreachable, 2 a usage error or a query the database refused.

Theorems:
* `ofCode_none_iff`, `ofCode_unreachable_iff`, `exit_three_iff`: psql's exit 0 is an answer; exit code 2, and only 2, is "unreachable", and only an unreachable store exits 3; every other code is a refusal (`ofCode_refused_iff`).
* `exits_distinct`: the four exit codes are four different numbers, so a typed no, an unreachable store and a refusal are never confused.
* `parse_nil`, `parse_word`, `parse_unknown`: a line is one command whose word is the line's first word, or a refusal; an unknown word (and the empty line) is a usage refusal, and `refusal_exit` says every refusal exits 2.
* `parse_ping`, `parse_snapshot`, `parse_outcomes`, `parse_open`, `parse_close`, `parse_fleet_view`, `parse_cancel`, `parse_release`, `parse_renew`, `parse_finish`, `parse_claim_head`, `parse_claim_id`, `parse_send` and `parse_send_defaults`: every verb's own line parses to its command; the claim's `-` is the head of the queue; a send's body and delay default to `{}` and `0`.
* `parse_wrong_arity`, `parse_not_number`: a verb with the wrong number of words is a usage refusal, and a number that is not one is refused naming it.
* `dispatch_id`: giving `Cmd.dispatch` the constructors as handlers returns the command: a handler is handed exactly the command's fields.
* `nonEmpty_empty`, `nonEmpty_some`, `readBool_t`, `readBool_f`, `readBool_empty`, `readBool_other`, `readMsg_empty`, `readClaim_empty`, `readClaim_not_json`, `ofJson_ok`, `ofJson_lacks_body`, `ofJson_example`: the readings of the store's answers, with the claim's row read only when it has all three fields. -/
@[expose] public section

namespace LungSpec
namespace QueueCli
open LeanJson.Compat

/-! ## Exit codes -/

def exitOk : Nat := 0
def exitNo : Nat := 10
def exitUnreachable : Nat := 3
def exitRefused : Nat := 2

/-- The four exit codes are four different numbers. -/
theorem exits_distinct : exitOk ≠ exitNo ∧ exitOk ≠ exitUnreachable ∧ exitOk ≠ exitRefused ∧ exitNo ≠ exitUnreachable ∧ exitNo ≠ exitRefused ∧ exitUnreachable ≠ exitRefused := by
  decide

/-- Success exits 0 and a typed no (nothing to give) exits 10. -/
def exitOfOpt {α : Type} : Option α → Nat
  | some _ => exitOk
  | none => exitNo

def exitOfBool (b : Bool) : Nat := if b then exitOk else exitNo

theorem exitOfBool_true : exitOfBool true = 0 := rfl
theorem exitOfBool_false : exitOfBool false = 10 := rfl
theorem exitOfOpt_some : exitOfOpt (some 7) = 0 := rfl
theorem exitOfOpt_none : exitOfOpt (none : Option Nat) = 10 := rfl

/-! ## Why a verb gave no answer: psql's exit code alone -/

/-- Why a verb gave no answer. -/
inductive Err where
  /-- The database could not be reached (psql's exit code 2): fail-stop, nothing started, never a local spool. -/
  | unreachable (words : String)
  /-- The database refused the query, or the client failed some other way (exit codes 3 and the rest), or the answer was not one the verb can have. -/
  | refused (words : String)
  deriving Repr

/-- The failure psql's exit code means, with the client's own words carried along: 0 is none (an answer), 2 is unreachable, every other code is a refusal. The words are never read. -/
def Err.ofCode (code : Nat) (words : String) : Option Err :=
  match code with
  | 0 => none
  | 2 => some (.unreachable words)
  | _ => some (.refused words)

/-- The exit code of a failure: 3 for an unreachable store, 2 for a refusal. -/
def Err.exit : Err → Nat
  | .unreachable _ => exitUnreachable
  | .refused _ => exitRefused

/-- What the tool says on stderr for a failure. -/
def Err.message : Err → String
  | .unreachable w => s!"lung-queue: queue unreachable: {w}"
  | .refused w => s!"lung-queue: {w}"

theorem ofCode_none_iff (n : Nat) (w : String) : Err.ofCode n w = none ↔ n = 0 := by
  unfold Err.ofCode; split <;> simp_all

theorem ofCode_unreachable_iff (n : Nat) (w v : String) : Err.ofCode n w = some (.unreachable v) ↔ n = 2 ∧ v = w := by
  unfold Err.ofCode; split <;> simp_all [eq_comm]

theorem ofCode_refused_iff (n : Nat) (w v : String) : Err.ofCode n w = some (.refused v) ↔ n ≠ 0 ∧ n ≠ 2 ∧ v = w := by
  unfold Err.ofCode; split <;> simp_all [eq_comm]

/-- Exit 3 means unreachable and unreachable means psql's exit code 2: no other code, and no wording, reaches exit 3. -/
theorem exit_three_iff (n : Nat) (w : String) : (∃ e, Err.ofCode n w = some e ∧ e.exit = exitUnreachable) ↔ n = 2 := by
  unfold Err.ofCode
  split <;> simp_all [Err.exit, exitUnreachable, exitRefused]

theorem ofCode_two : Err.ofCode 2 "down" = some (.unreachable "down") := rfl
theorem ofCode_three : Err.ofCode 3 "could not connect" = some (.refused "could not connect") := rfl
theorem ofCode_zero : Err.ofCode 0 "" = none := rfl
theorem exit_unreachable_example : (Err.unreachable "x").exit = 3 := rfl
theorem exit_refused_example : (Err.refused "x").exit = 2 := rfl

/-! ## The command line -/

/-- A command line read: one command, with its numbers already numbers. -/
inductive Cmd where
  | send (q id body : String) (delay : Nat)
  | claim (q : String) (id : Option String) (lease : Nat)
  | renew (q : String) (msg gen lease : Nat)
  | finish (q : String) (msg gen : Nat) (outcome : String)
  | snapshot (q : String)
  | outcomes (q : String)
  | cancel (q id : String)
  | release (q : String) (msg : Nat)
  | open_ (q : String)
  | close (q : String)
  | fleetView (tenant : String)
  | fleetPublish (tenant : String)
  | todaySummary (asJson : Bool)
  | itemsPage (limit offset : Nat) (status q project : Option String)
  | health (days : Option Nat) (human : Bool)
  | register (asJson : Bool)
  | registerImport (seedPath : String)
  | providers (project : Option String)
  | providersImport (filePath : String)
  | stewardReport (project : Option String)
  | decisions (asJson : Bool) (project : Option String)
  | decisionsImport (path : String)
  | hosts (asJson : Bool) (hostId : Option String)
  | hostsImport (filePath : String)
  | projectInit (filePath : String)
  | doctor (asJson : Bool)
  | ping
  | submitAssignment (item : String)
  | assignmentResult (engagement item : String)
  | findingPort (engagement item : String)
  | delegatePort (engagement item : String)
  | specialists (session : String)
  | requestFinding (session request profile version : String)
  | investigations (session : String)
  | cancelInvestigation (session request : String)
  deriving Repr

/-- The word that names the command. -/
def Cmd.word : Cmd → String
  | .send .. => "send" | .claim .. => "claim" | .renew .. => "renew" | .finish .. => "finish" | .snapshot .. => "snapshot" | .outcomes .. => "outcomes"
  | .cancel .. => "cancel" | .release .. => "release" | .open_ .. => "open" | .close .. => "close" | .fleetView .. => "fleet-view" | .fleetPublish .. => "fleet-publish" | .todaySummary .. => "today-summary" | .itemsPage .. => "items-page" | .health .. => "health" | .register .. => "register" | .registerImport .. => "register" | .providers .. => "providers" | .providersImport .. => "providers" | .stewardReport .. => "steward-report" | .decisions .. => "decisions" | .decisionsImport .. => "decisions" | .hosts .. => "hosts" | .hostsImport .. => "hosts" | .projectInit .. => "project-init" | .doctor .. => "doctor" | .ping => "ping"
  | .submitAssignment .. => "submit-assignment"
  | .assignmentResult .. => "assignment-result"
  | .findingPort .. => "finding-port"
  | .delegatePort .. => "delegate-port"
  | .specialists .. => "specialists"
  | .requestFinding .. => "request-finding"
  | .investigations .. => "investigations"
  | .cancelInvestigation .. => "cancel-investigation"

/-- The verbs, in the usage text's order. -/
def verbs : List String := ["send", "claim", "renew", "finish", "snapshot", "outcomes", "cancel", "release", "open", "close", "fleet-view", "fleet-publish", "today-summary", "items-page", "health", "register", "providers", "steward-report", "decisions", "hosts", "project-init", "doctor", "ping", "submit-assignment", "assignment-result", "finding-port", "delegate-port", "specialists", "request-finding", "investigations", "cancel-investigation"]

def usageText : String := "usage: lung-queue send QUEUE ID [BODY_JSON] [DELAY_S] | claim QUEUE ID|- LEASE_S | renew QUEUE MSG GEN LEASE_S | finish QUEUE MSG GEN OUTCOME_JSON | snapshot QUEUE | outcomes QUEUE | cancel QUEUE ID | release QUEUE MSG | open QUEUE | close QUEUE | fleet-view TENANT | fleet-publish TENANT | health [--human] [DAYS] | register [--json | import [SEED_JSON]] | providers [PROJECT | import FILE] | steward-report [PROJECT] | decisions [--json] [PROJECT] | decisions import FILE_OR_DIR | hosts [--json] [HOST_ID] | hosts import FILE | project-init FILE | doctor [--json] | submit-assignment ITEM_UUID | assignment-result ENGAGEMENT_UUID ITEM_UUID | finding-port ENGAGEMENT_UUID ITEM_UUID | delegate-port ENGAGEMENT_UUID ITEM_UUID | specialists SESSION | request-finding SESSION REQUEST_UUID PROFILE VERSION < SOURCE_JSON | investigations SESSION | cancel-investigation SESSION REQUEST_UUID | ping (health: the fleet's health over the outcome rows of the last DAYS days (all of the record without DAYS) as one JSON document on standard output, or with --human as text: read-only; fleet-publish: the same view sent as one authenticated PUT to the host profile's fleet_ingest_url (the profile also names fleet_ingest_token_env, the NAME of the environment variable that holds the token, and fleet_publish_timeout_ms); an unchanged view is not sent again; exit 0 published or unchanged, 10 the edge refused it, 3 the edge is unreachable, 2 a refusal; fleet-view: the console's view of the live pool, one JSON document on standard output (the host profile must carry fleet_bucket_seconds, the trend bucket in seconds))"

/-- A line the tool will not run. -/
inductive Refusal where
  /-- An unknown word, or a known one with the wrong number of arguments. -/
  | usage
  /-- A word that had to be a number and is not. -/
  | notNumber (s : String)
  deriving Repr

def Refusal.message : Refusal → String
  | .usage => usageText
  | .notNumber s => s!"lung-queue: {s} is not a number"

/-- Every refusal exits 2. -/
def Refusal.exit (_ : Refusal) : Nat := exitRefused

theorem refusal_exit (r : Refusal) : r.exit = exitRefused := rfl

def num (s : String) : Except Refusal Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error (.notNumber s)

/-- `hosts`'s words: `[--json] [HOST_ID] | import FILE`; anything else is a refusal. -/
def parseHosts : List String → Except Refusal Cmd
  | [] => pure (.hosts false none)
  | ["--json"] => pure (.hosts true none)
  | ["import", p] => pure (.hostsImport p)
  | ["--json", h] => if h == "import" || h == "--json" then .error .usage else pure (.hosts true (some h))
  | [h, "--json"] => if h == "import" || h == "--json" then .error .usage else pure (.hosts true (some h))
  | [h] => if h == "import" then .error .usage else pure (.hosts false (some h))
  | _ => .error .usage

/-- `decisions`'s words: `[--json] [PROJECT] | import FILE_OR_DIR`; anything else is a refusal. -/
def parseDecisions : List String → Except Refusal Cmd
  | [] => pure (.decisions false none)
  | ["--json"] => pure (.decisions true none)
  | ["import", p] => pure (.decisionsImport p)
  | ["--json", p] => if p == "import" || p == "--json" then .error .usage else pure (.decisions true (some p))
  | [p, "--json"] => if p == "import" || p == "--json" then .error .usage else pure (.decisions true (some p))
  | [p] => if p == "import" then .error .usage else pure (.decisions false (some p))
  | _ => .error .usage

/-- `health`'s words: `[--human] [DAYS]` in either order, a number of days or none; anything else is a refusal. -/
def parseHealth : List String → Except Refusal Cmd
  | [] => pure (.health none false)
  | ["--human"] => pure (.health none true)
  | [d] => do let n ← num d; pure (.health (some n) false)
  | ["--human", d] => do let n ← num d; pure (.health (some n) true)
  | [d, "--human"] => do let n ← num d; pure (.health (some n) true)
  | _ => .error .usage


/-- `today-summary`'s words: `[--json]`. -/
def parseTodaySummary : List String → Except Refusal Cmd
  | [] => pure (.todaySummary false)
  | ["--json"] => pure (.todaySummary true)
  | _ => .error .usage

/-- `items-page`'s flags: `[--limit N] [--offset N] [--status S] [--q Q] [--project P]`. -/
def parseItemsPageFlags : List String → Nat → Nat → Option String → Option String → Option String → Except Refusal Cmd
  | [], limit, offset, status, q, proj => pure (.itemsPage limit offset status q proj)
  | "--limit" :: n :: rest, _, offset, status, q, proj => do
    let v ← num n
    parseItemsPageFlags rest v offset status q proj
  | "--offset" :: n :: rest, limit, _, status, q, proj => do
    let v ← num n
    parseItemsPageFlags rest limit v status q proj
  | "--status" :: s :: rest, limit, offset, _, q, proj =>
    parseItemsPageFlags rest limit offset (if s == "" then none else some s) q proj
  | "--q" :: qv :: rest, limit, offset, status, _, proj =>
    parseItemsPageFlags rest limit offset status (if qv == "" then none else some qv) proj
  | "--project" :: p :: rest, limit, offset, status, q, _ =>
    parseItemsPageFlags rest limit offset status q (if p == "" then none else some p)
  | _, _, _, _, _, _ => .error .usage

def parseItemsPage (rest : List String) : Except Refusal Cmd :=
  parseItemsPageFlags rest 20 0 none none none

/-- The command line as a typed command or a refusal. Numbers are read left to right, so the first one that is not a number is the one named. A send's body defaults to `{}` and its delay to `0`; a claim's id `-` is the head of the queue. -/
def parse : List String → Except Refusal Cmd
  | "send" :: q :: id :: rest => do
    let (body, delay) := match rest with | [] => ("{}", "0") | [b] => (b, "0") | b :: d :: _ => (b, d)
    let d ← num delay
    pure (.send q id body d)
  | ["claim", q, id, lease] => do
    let l ← num lease
    pure (.claim q (if id == "-" then none else some id) l)
  | ["renew", q, m, g, l] => do
    let m ← num m
    let g ← num g
    let l ← num l
    pure (.renew q m g l)
  | ["finish", q, m, g, o] => do
    let m ← num m
    let g ← num g
    pure (.finish q m g o)
  | ["snapshot", q] => pure (.snapshot q)
  | ["outcomes", q] => pure (.outcomes q)
  | ["cancel", q, id] => pure (.cancel q id)
  | ["release", q, m] => do
    let m ← num m
    pure (.release q m)
  | ["open", q] => pure (.open_ q)
  | ["close", q] => pure (.close q)
  | ["fleet-view", t] => pure (.fleetView t)
  | ["fleet-publish", t] => pure (.fleetPublish t)
  | "today-summary" :: rest => parseTodaySummary rest
  | "items-page" :: rest => parseItemsPage rest
  | "health" :: rest => parseHealth rest
  | ["register"] => pure (.register false)
  | ["register", "--json"] => pure (.register true)
  | ["register", "import"] => pure (.registerImport "docs/seed/register-seed.json")
  | ["register", "import", p] => pure (.registerImport p)
  | ["providers"] => pure (.providers none)
  | ["providers", "import", p] => pure (.providersImport p)
  | ["providers", p] => pure (.providers (some p))
  | ["steward-report"] => pure (.stewardReport none)
  | ["steward-report", p] => pure (.stewardReport (some p))
  | "decisions" :: rest => parseDecisions rest
  | "hosts" :: rest => parseHosts rest
  | ["project-init", p] => pure (.projectInit p)
  | ["doctor"] => pure (.doctor false)
  | ["doctor", "--json"] => pure (.doctor true)
  | ["ping"] => pure .ping
  | ["submit-assignment", id] => pure (.submitAssignment id)
  | ["assignment-result", engagement, item] => pure (.assignmentResult engagement item)
  | ["finding-port", engagement, item] => pure (.findingPort engagement item)
  | ["delegate-port", engagement, item] => pure (.delegatePort engagement item)
  | ["specialists", session] => pure (.specialists session)
  | ["request-finding", session, request, profile, version] => pure (.requestFinding session request profile version)
  -- Keep the session controls together. A single larger string match hits
  -- Lean 4.37's private strLitCodes declaration in public equation proofs.
  | rest => match rest with
    | ["investigations", session] => pure (.investigations session)
    | ["cancel-investigation", session, req] => pure (.cancelInvestigation session req)
    | _ => .error .usage

/-- `hosts`'s parse is a `hosts` command. -/
theorem parseHosts_word (rest : List String) (c : Cmd) (h : parseHosts rest = .ok c) : c.word = "hosts" := by
  unfold parseHosts at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h

/-- `decisions`'s parse is a `decisions` command. -/
theorem parseDecisions_word (rest : List String) (c : Cmd) (h : parseDecisions rest = .ok c) : c.word = "decisions" := by
  unfold parseDecisions at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h

/-- `health`'s parse is a `health` command. -/
theorem parseHealth_word (rest : List String) (c : Cmd) (h : parseHealth rest = .ok c) : c.word = "health" := by
  unfold parseHealth at h
  split at h
  · cases h; rfl
  · cases h; rfl
  all_goals first
    | (simp only [bind, Except.bind, pure, Except.pure] at h; split at h <;> first | (cases h; rfl) | (cases h))
    | cases h

/-- `today-summary`'s parse is a `today-summary` command. -/
theorem parseTodaySummary_word (rest : List String) (c : Cmd) (h : parseTodaySummary rest = .ok c) : c.word = "today-summary" := by
  unfold parseTodaySummary at h
  split at h <;> cases h <;> rfl

/-- `items-page`'s parse is an `items-page` command. -/
theorem parseItemsPageFlags_word (rest : List String) (limit offset : Nat) (status q proj : Option String) (c : Cmd)
    (h : parseItemsPageFlags rest limit offset status q proj = .ok c) : c.word = "items-page" := by
  fun_induction parseItemsPageFlags rest limit offset status q proj with
  | case1 => cases h; rfl
  | case2 n rest' limit offset status q proj ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · exact ih _ h
  | case3 n rest' limit offset status q proj ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · exact ih _ h
  | case4 s rest' limit offset status q proj ih => exact ih h
  | case5 qv rest' limit offset status q proj ih => exact ih h
  | case6 p rest' limit offset status q proj ih => exact ih h
  | case7 => cases h

theorem parseItemsPage_word (rest : List String) (c : Cmd) (h : parseItemsPage rest = .ok c) : c.word = "items-page" :=
  parseItemsPageFlags_word rest 20 0 none none none c h

/-- The empty line is a usage refusal. -/
theorem parse_nil : parse [] = .error .usage := rfl

/-- A line that parses is one command, and the command's word is the line's first word: no line is two commands. -/
theorem parse_word (args : List String) (c : Cmd) (h : parse args = .ok c) : args.head? = some c.word := by
  unfold parse at h
  split at h
  · rename_i q id rest
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i d hd
      cases h; rfl
  · rename_i q id lease
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rfl
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i rest
    simp [parseTodaySummary_word rest c h]
  · rename_i rest
    simp [parseItemsPage_word rest c h]
  · rename_i rest
    simp [parseHealth_word rest c h]
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i rest
    simp [parseDecisions_word rest c h]
  · rename_i rest
    simp [parseHosts_word rest c h]
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h <;> rfl

/-- Composable engagements roadmap L05/L10: only the session selector
    crosses this boundary. PostgreSQL must independently establish authority. -/
theorem specialists_args (args : List String) (session : String) :
    parse ("specialists" :: args) = .ok (.specialists session) ↔ args = [session] := by
  cases args with
  | nil => simp [parse]
  | cons a rest => cases rest <;> simp [parse, pure, Except.pure]

example : parse ["specialists", "chat"] = .ok (.specialists "chat") := rfl

/-- A word that names no command is a usage refusal, whatever follows it. -/
theorem parse_unknown (w : String) (rest : List String) (h : w ∉ verbs) : parse (w :: rest) = .error .usage := by
  unfold parse
  split
  case h_37 => split <;> first | rfl | (exfalso; apply h; rename_i eq; rw [(List.cons.inj eq).1]; simp [verbs])
  all_goals exfalso; apply h; rename_i eq; rw [(List.cons.inj eq).1]; simp [verbs]

theorem parse_ping : parse ["ping"] = .ok .ping := rfl

/-- Composable engagements L10, “Charge the undertaking, not the window”.
    The dedicated producer supplies only an assignment identifier, never a
    project, packet or funding override. PostgreSQL authenticates the login
    and resolves the assignment; this proves only the native command shape. -/
theorem submit_assignment_args (args : List String) (id : String) :
    parse ("submit-assignment" :: args) = .ok (.submitAssignment id) ↔ args = [id] := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [parse, pure, Except.pure]

example : parse ["submit-assignment", "item"] = .ok (.submitAssignment "item") := rfl
example : parse ["submit-assignment", "item", "other-project"] = .error .usage := rfl

def assignmentQuery (id : String) : String × List (String × String) :=
  ("select lung_engagement.submit(:'item'::uuid)", [("item", id)])
theorem parse_register : parse ["register"] = .ok (.register false) := rfl
theorem parse_register_json : parse ["register", "--json"] = .ok (.register true) := rfl
theorem parse_register_import : parse ["register", "import"] = .ok (.registerImport "docs/seed/register-seed.json") := rfl
theorem parse_register_import_path : parse ["register", "import", "x.json"] = .ok (.registerImport "x.json") := rfl
theorem parse_providers : parse ["providers"] = .ok (.providers none) := rfl
theorem parse_providers_project : parse ["providers", "lung"] = .ok (.providers (some "lung")) := rfl
theorem parse_providers_import : parse ["providers", "import", "p.json"] = .ok (.providersImport "p.json") := rfl
theorem parse_decisions : parse ["decisions"] = .ok (.decisions false none) := rfl
theorem parse_decisions_json : parse ["decisions", "--json"] = .ok (.decisions true none) := rfl
theorem parse_decisions_json_proj : parse ["decisions", "--json", "alpha"] = .ok (.decisions true (some "alpha")) := rfl
theorem parse_decisions_import : parse ["decisions", "import", "docs/decisions"] = .ok (.decisionsImport "docs/decisions") := rfl
theorem parse_decisions_import_missing : parse ["decisions", "import"] = .error .usage := rfl
theorem parse_hosts : parse ["hosts"] = .ok (.hosts false none) := rfl
theorem parse_hosts_json : parse ["hosts", "--json"] = .ok (.hosts true none) := rfl
theorem parse_hosts_json_id : parse ["hosts", "--json", "worker-01"] = .ok (.hosts true (some "worker-01")) := rfl
theorem parse_hosts_import : parse ["hosts", "import", "host.json"] = .ok (.hostsImport "host.json") := rfl
theorem parse_hosts_import_missing : parse ["hosts", "import"] = .error .usage := rfl
theorem parse_project_init : parse ["project-init", "proj.json"] = .ok (.projectInit "proj.json") := rfl
theorem parse_project_init_missing : parse ["project-init"] = .error .usage := rfl
theorem parse_doctor : parse ["doctor"] = .ok (.doctor false) := rfl
theorem parse_doctor_json : parse ["doctor", "--json"] = .ok (.doctor true) := rfl
theorem parse_doctor_bad : parse ["doctor", "--bogus"] = .error .usage := rfl
theorem parse_snapshot : parse ["snapshot", "pool"] = .ok (.snapshot "pool") := rfl
theorem parse_outcomes : parse ["outcomes", "pool"] = .ok (.outcomes "pool") := rfl
theorem parse_open : parse ["open", "pool"] = .ok (.open_ "pool") := rfl
theorem parse_close : parse ["close", "pool"] = .ok (.close "pool") := rfl
/-- `fleet-view` takes exactly one word, the tenant. -/
theorem parse_fleet_view : parse ["fleet-view", "t"] = .ok (.fleetView "t") ∧ parse ["fleet-view"] = .error .usage ∧ parse ["fleet-view", "a", "b"] = .error .usage := ⟨rfl, rfl, rfl⟩
/-- `fleet-publish` takes exactly one word, the tenant. -/
theorem parse_fleet_publish : parse ["fleet-publish", "t"] = .ok (.fleetPublish "t") ∧ parse ["fleet-publish"] = .error .usage ∧ parse ["fleet-publish", "a", "b"] = .error .usage := ⟨rfl, rfl, rfl⟩
/-- `health` takes `[--human] [DAYS]`: no word, days, the flag, both in either order; a word that is no number is refused naming it, more words are a usage refusal. -/
theorem parse_health (n : Nat) (h : num "7" = .ok n) : parse ["health"] = .ok (.health none false) ∧ parse ["health", "--human"] = .ok (.health none true)
    ∧ parse ["health", "7"] = .ok (.health (some n) false) ∧ parse ["health", "7", "--human"] = .ok (.health (some n) true)
    ∧ parse ["health", "--human", "7"] = .ok (.health (some n) true) ∧ parse ["health", "1", "2", "3"] = .error .usage := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> simp [parse, parseHealth, h, bind, Except.bind, pure, Except.pure]
theorem parse_health_not_number (h : "x".toNat? = none) : parse ["health", "x"] = .error (.notNumber "x") := by
  simp [parse, parseHealth, num, h, bind, Except.bind]
theorem parse_cancel : parse ["cancel", "pool", "x"] = .ok (.cancel "pool" "x") := rfl

/-- The wrong number of words for a verb is a usage refusal. -/
theorem parse_wrong_arity : parse ["snapshot"] = .error .usage ∧ parse ["ping", "x"] = .error .usage ∧ parse ["renew", "pool", "1"] = .error .usage := ⟨rfl, rfl, rfl⟩

theorem parse_today_summary : parse ["today-summary", "--json"] = .ok (.todaySummary true) := rfl
theorem parse_items_page : parse ["items-page", "--status", "open"] = .ok (.itemsPage 20 0 (some "open") none none) := rfl

theorem parseHosts_witness : ∃ c, parseHosts ["--json", "worker-01"] = .ok c ∧ c.word = "hosts" := ⟨_, rfl, rfl⟩
theorem parseDecisions_witness : ∃ c, parseDecisions ["--json", "alpha"] = .ok c ∧ c.word = "decisions" := ⟨_, rfl, rfl⟩
theorem parseHealth_witness : ∃ c, parseHealth ["--human"] = .ok c ∧ c.word = "health" := ⟨_, rfl, rfl⟩
theorem parseTodaySummary_witness : ∃ c, parseTodaySummary ["--json"] = .ok c ∧ c.word = "today-summary" := ⟨_, rfl, rfl⟩
theorem parseItemsPage_witness : ∃ c, parseItemsPage ["--status", "open"] = .ok c ∧ c.word = "items-page" := ⟨_, rfl, rfl⟩
theorem parse_word_witness : ∃ c, parse ["ping"] = .ok c ∧ ["ping"].head? = some c.word := ⟨_, rfl, rfl⟩
theorem parse_unknown_example : parse ["bogus"] = .error .usage := rfl
theorem parse_unknown_witness : "bogus" ∉ verbs ∧ parse ["bogus"] = .error .usage := ⟨by decide, rfl⟩

theorem parse_claim_head (n : Nat) (h : num "120" = .ok n) : parse ["claim", "pool", "-", "120"] = .ok (.claim "pool" none n) := by
  simp [parse, h, bind, Except.bind, pure, Except.pure]

theorem parse_claim_id (n : Nat) (h : num "120" = .ok n) : parse ["claim", "pool", "x", "120"] = .ok (.claim "pool" (some "x") n) := by
  simp [parse, h, bind, Except.bind, pure, Except.pure]

theorem parse_send (n : Nat) (h : num "5" = .ok n) : parse ["send", "pool", "x", "{}", "5"] = .ok (.send "pool" "x" "{}" n) := by
  simp [parse, h, bind, Except.bind, pure, Except.pure]

theorem parse_send_defaults (n : Nat) (h : num "0" = .ok n) : parse ["send", "pool", "x"] = .ok (.send "pool" "x" "{}" n) := by
  simp [parse, h, bind, Except.bind, pure, Except.pure]

theorem parse_release (n : Nat) (h : num "7" = .ok n) : parse ["release", "pool", "7"] = .ok (.release "pool" n) := by
  simp [parse, h, bind, Except.bind, pure, Except.pure]

theorem parse_renew (m g l : Nat) (hm : num "1" = .ok m) (hg : num "2" = .ok g) (hl : num "30" = .ok l) :
    parse ["renew", "pool", "1", "2", "30"] = .ok (.renew "pool" m g l) := by
  simp [parse, hm, hg, hl, bind, Except.bind, pure, Except.pure]

theorem parse_finish (m g : Nat) (hm : num "1" = .ok m) (hg : num "2" = .ok g) :
    parse ["finish", "pool", "1", "2", "{}"] = .ok (.finish "pool" m g "{}") := by
  simp [parse, hm, hg, bind, Except.bind, pure, Except.pure]

/-- A number that is not one is refused, naming it. -/
theorem parse_not_number (h : "soon".toNat? = none) : parse ["claim", "pool", "x", "soon"] = .error (.notNumber "soon") := by
  simp [parse, num, h, bind, Except.bind]

/-! ## Handing a command to the handler without the handler branching -/

/-- One handler per command: the boundary supplies what each command does, the spec chooses which one runs. -/
structure Handlers (α : Type) where
  send : String → String → String → Nat → α
  claim : String → Option String → Nat → α
  renew : String → Nat → Nat → Nat → α
  finish : String → Nat → Nat → String → α
  snapshot : String → α
  outcomes : String → α
  cancel : String → String → α
  release : String → Nat → α
  open_ : String → α
  close : String → α
  fleetView : String → α
  fleetPublish : String → α
  todaySummary : Bool → α
  itemsPage : Nat → Nat → Option String → Option String → Option String → α
  health : Option Nat → Bool → α
  register : Bool → α
  registerImport : String → α
  providers : Option String → α
  providersImport : String → α
  stewardReport : Option String → α
  decisions : Bool → Option String → α
  decisionsImport : String → α
  hosts : Bool → Option String → α
  hostsImport : String → α
  projectInit : String → α
  doctor : Bool → α
  ping : α
  submitAssignment : String → α
  assignmentResult : String → String → α
  findingPort : String → String → α
  delegatePort : String → String → α
  specialists : String → α
  requestFinding : String → String → String → String → α
  investigations : String → α
  cancelInvestigation : String → String → α

def Cmd.dispatch {α : Type} (h : Handlers α) : Cmd → α
  | .send q id b d => h.send q id b d
  | .claim q id l => h.claim q id l
  | .renew q m g l => h.renew q m g l
  | .finish q m g o => h.finish q m g o
  | .snapshot q => h.snapshot q
  | .outcomes q => h.outcomes q
  | .cancel q id => h.cancel q id
  | .release q m => h.release q m
  | .open_ q => h.open_ q
  | .close q => h.close q
  | .fleetView t => h.fleetView t
  | .fleetPublish t => h.fleetPublish t
  | .todaySummary j => h.todaySummary j
  | .itemsPage l o s q p => h.itemsPage l o s q p
  | .health d t => h.health d t
  | .register j => h.register j
  | .registerImport p => h.registerImport p
  | .providers p => h.providers p
  | .providersImport p => h.providersImport p
  | .stewardReport p => h.stewardReport p
  | .decisions j p => h.decisions j p
  | .decisionsImport p => h.decisionsImport p
  | .hosts j hid => h.hosts j hid
  | .hostsImport p => h.hostsImport p
  | .projectInit p => h.projectInit p
  | .doctor j => h.doctor j
  | .ping => h.ping
  | .submitAssignment id => h.submitAssignment id
  | .assignmentResult engagement item => h.assignmentResult engagement item
  | .findingPort engagement item => h.findingPort engagement item
  | .delegatePort engagement item => h.delegatePort engagement item
  | .specialists session => h.specialists session
  | .requestFinding s r p v => h.requestFinding s r p v
  | .investigations s => h.investigations s
  | .cancelInvestigation s r => h.cancelInvestigation s r

/-- The handlers that rebuild the command: a handler gets exactly the fields the line carried. -/
def Handlers.id : Handlers Cmd := ⟨.send, .claim, .renew, .finish, .snapshot, .outcomes, .cancel, .release, .open_, .close, .fleetView, .fleetPublish, .todaySummary, .itemsPage, .health, .register, .registerImport, .providers, .providersImport, .stewardReport, .decisions, .decisionsImport, .hosts, .hostsImport, .projectInit, .doctor, .ping, .submitAssignment, .assignmentResult, .findingPort, .delegatePort, .specialists, .requestFinding, .investigations, .cancelInvestigation⟩

theorem dispatch_id (c : Cmd) : c.dispatch Handlers.id = c := by
  cases c <;> rfl

/-! ## Reading the store's answers -/

/-- A query that answers one boolean: `t` true, `f` (or nothing) false, anything else is not an answer. -/
def readBool (r : String) : Except String Bool :=
  match r with
  | "t" => .ok true
  | "f" => .ok false
  | "" => .ok false
  | _ => .error s!"unexpected answer: {r}"

theorem readBool_t : readBool "t" = .ok true := rfl
theorem readBool_f : readBool "f" = .ok false := rfl
theorem readBool_empty : readBool "" = .ok false := rfl
theorem readBool_other : readBool "x" = .error "unexpected answer: x" := rfl

/-- `lung.send`'s answer: the message id, or none (an empty answer: this id was sent before). -/
def readMsg (r : String) : Except String (Option Nat) :=
  match r with
  | "" => .ok none
  | _ =>
    match r.toNat? with
    | some n => .ok (some n)
    | none => .error s!"send: the database answered {r}, not a number"

theorem readMsg_empty : readMsg "" = .ok none := rfl

/-- What a claim hands the claimant: the message, its delivery number (the fencing token of every renewal and of the finish) and the item's body. -/
structure Claimed where
  msg : Nat
  gen : Nat
  body : Json

/-- The line the tool prints for a claim. -/
def Claimed.line (c : Claimed) : String := (Json.mkObj [("msg_id", toJson c.msg), ("gen", toJson c.gen), ("body", c.body)]).compress

/-- A claim's row, read: all of `msg_id`, `gen` and `body`, or nothing. -/
def Claimed.ofJson (j : Json) : Except String Claimed :=
  match j.getObjVal? "msg_id" >>= (·.getNat?), j.getObjVal? "gen" >>= (·.getNat?), j.getObjVal? "body" with
  | .ok m, .ok g, .ok b => .ok ⟨m, g, b⟩
  | _, _, _ => .error "claim: the answer lacks msg_id, gen or body"

/-- `lung.claim`'s answer: nothing (an empty answer), the claim, or an answer that is not one. -/
def readClaim (r : String) : Except String (Option Claimed) :=
  match r with
  | "" => .ok none
  | _ =>
    match Json.parse r with
    | .error e => .error s!"claim: the answer is not JSON: {e}"
    | .ok j => (Claimed.ofJson j).map some

theorem readClaim_empty : readClaim "" = .ok none := rfl

/-- A row that lacks its body is not a claim. -/
theorem ofJson_lacks_body (j : Json) (e : String) (h : j.getObjVal? "body" = .error e) : Claimed.ofJson j = .error "claim: the answer lacks msg_id, gen or body" := by
  unfold Claimed.ofJson
  rw [h]
  split <;> simp_all

/-- A claim is read only from a row that has all three fields, and carries them. -/
theorem ofJson_ok (j : Json) (c : Claimed) (h : Claimed.ofJson j = .ok c) :
    j.getObjVal? "msg_id" >>= (·.getNat?) = .ok c.msg ∧ j.getObjVal? "gen" >>= (·.getNat?) = .ok c.gen ∧ j.getObjVal? "body" = .ok c.body := by
  unfold Claimed.ofJson at h
  split at h
  · cases h
    exact ⟨‹_›, ‹_›, ‹_›⟩
  · cases h

/-- Non-vacuity: the row the tool itself prints is read back (a row built as the SQL builds it). -/
theorem ofJson_example : ∃ c, Claimed.ofJson (Json.mkObj [("msg_id", toJson 5), ("gen", toJson 2), ("body", Json.mkObj [("x", toJson 1)])]) = .ok c ∧ c.msg = 5 ∧ c.gen = 2 :=
  ⟨_, rfl, rfl, rfl⟩

theorem ofJson_missing_example : (Claimed.ofJson (Json.mkObj [("msg_id", toJson 5)])).toOption.isNone = true := by
  rfl

theorem ofJson_lacks_body_witness :
    (Json.mkObj [("msg_id", toJson 5)]).getObjVal? "body" = .error "property not found: body" ∧
    Claimed.ofJson (Json.mkObj [("msg_id", toJson 5)]) = .error "claim: the answer lacks msg_id, gen or body" :=
  ⟨rfl, rfl⟩

/-- An answer that is not JSON is a refusal (the word is the parser's own: `Json.parse` never accepts it). -/
theorem readClaim_not_json (r : String) (e : String) (h : Json.parse r = .error e) (hne : r ≠ "") : readClaim r = .error s!"claim: the answer is not JSON: {e}" := by
  unfold readClaim
  split <;> simp_all

/-! ## Small readings -/

/-- An environment value, where an empty one is none (the variable is unset). -/
def nonEmpty (o : Option String) : Option String := o.filter (· ≠ "")

theorem nonEmpty_empty : nonEmpty (some "") = none := by decide
theorem nonEmpty_some : nonEmpty (some "x") = some "x" := by decide

/-- The rows of an answer: one per non-empty line. -/
def rows (s : String) : List String := (s.splitOn "\n").filter (· ≠ "")

/-- The client command: the words of `LUNG_POOL_PSQL`, or `psql`. -/
def clientOf : Option String → Array String
  | some s => ((s.splitOn " ").filter (· ≠ "")).toArray
  | none => #["timeout", "60", "psql"]   -- every call of the store is bounded (docs/limits.md, "psql call"): psql's own connect timeout covers only the connect, and a stalled query waits for ever

/-- This host's short name: the hostname up to its first dot. -/
def shortHost (hostname : String) : String := (hostname.splitOn ".").headD hostname

end QueueCli
/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

example : QueueCli.exitOfBool true = QueueCli.exitOk := by decide +kernel
example : QueueCli.exitOfBool false = QueueCli.exitNo := by decide +kernel
example : QueueCli.exitOfOpt (none : Option Nat) = QueueCli.exitNo := by decide +kernel

end LungSpec

end
