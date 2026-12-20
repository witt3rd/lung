import LungSpec.DispatchRunWorld
import LungSpec.FindingSource
import LungSpec.EngagementResult
import LungSpec.ProviderConfig
import LungSpec.ChatTrace
import LungSpec.Spend
import LungSpec.Money
import VbmJournal.Sha256

/-! Composable engagements step 1. A supervisor consumes one database grant,
    not a caller's command or a code candidate. The existing VBM run machine
    supplies renewal, stop and finish. The store owns the generation fence. -/
namespace LungSpec.DispatchFinding
open LeanJson.Compat VbmDispatcher

/-- Composable engagements L10, “settled charges plus outstanding commitments
    plus proposed exposure must fit ... after its reserve floor”. Apply the same
    whole-fuse comparison as Spend to the locked receipt's *remaining* balance.
    This assumes the store provided the pre-insert totals. It does not prove
    a provider bounds the final call or attest an external charge. -/
def funded (remaining held floor exposure : Nat) : Bool :=
  exposure > 0 && Spend.admit remaining (held + floor) exposure -- tier1-allow: Spend.admit is the existing whole-fuse predicate

theorem funded_bound (remaining held floor exposure : Nat)
    (h : funded remaining held floor exposure = true) :
    0 < exposure ∧ held + exposure + floor ≤ remaining := by
  have both := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true both.1, ?_⟩
  rw [Nat.add_right_comm]
  exact Spend.admit_bound remaining (held + floor) exposure both.2

example : funded 40 25 5 10 = true := by decide
example : funded 40 35 5 10 = false := by decide
example : funded 40 25 5 0 = false := by decide

/-- Project execution contract, docs/composable-engagements/ROADMAP.md:
    “Resolve from trusted state.” Reuse the provider registry's typed codecs.
    The host may decline, but it supplies neither route nor account. -/
structure Binding where
  project : String
  provider : ProviderConfig.DbProviderRow
  route : ProviderConfig.DbRouteRow
  endpoint : String

def aligned (project providerProject routeProject provider hop : String) : Bool :=
  providerProject == project && routeProject == project && provider == hop

theorem one_project (project p r provider hop : String)
    (h : aligned project p r provider hop = true) : p = project ∧ r = project ∧ provider = hop := by
  simp [aligned] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

example : aligned "p" "p" "p" "a" "a" = true := by decide
example : aligned "p" "other" "p" "a" "a" = false := by decide

def bindingOf (b : Json) : Option Binding := do
  let project ← EngagementResult.field b "project"
  let p ← (b.getObjVal? "provider").toOption
  let r ← (b.getObjVal? "model").toOption
  let .ok ([provider],[route]) := ProviderConfig.decodeDbRows [p.compress] [r.compress] | none
  guard (aligned project provider.projectId route.projectId provider.ref.val route.providerRef.val)
  guard (!project.isEmpty && route.hopOrder == 0 && route.version > 0 && provider.version > 0)
  let endpoint ← ProviderConfig.adapterBaseUrl provider.adapter
  guard (!endpoint.trimAscii.isEmpty)
  return ⟨project,provider,route,endpoint⟩

def exposureOf (j : Json) : Option Nat := do
  let n := fun k => (j.getObjValAs? Nat k).toOption
  let exposure ← n "max_pico"
  guard (EngagementResult.field j "unit" == some "money(USD)" && (← n "ledger_version") > 0)
  guard (funded (← n "remaining_pico") (← n "held_pico") (← n "floor_pico") exposure)
  return exposure

structure Ticket where
  msg : Nat
  gen : Nat
  revision : String
  intent : String
  lease : Nat
  beat : Nat
  poll : Nat
  grace : Nat
  deadline : Nat
  maxPico : Nat
  binding : Binding

def prompt (t : Ticket) := FindingSource.wire t.revision t.intent

def decode (raw : String) : Option Ticket := do
  let j ← (Json.parse raw).toOption
  let n := fun k => (j.getObjValAs? Nat k).toOption
  let s := fun k => EngagementResult.field j k
  let binding ← bindingOf (← (j.getObjVal? "binding").toOption)
  let exposure ← exposureOf j
  let own ← exposureOf (← (j.getObjVal? "project_budget").toOption)
  guard (own == exposure)
  guard (Money.ofDecimal (Money.toDecimal exposure) == some exposure)
  let t : Ticket := ⟨← n "msg", ← n "gen", ← s "revision", ← s "intent", ← n "lease",
    ← n "beat", ← n "poll", ← n "grace", ← n "deadline", exposure, binding⟩
  guard (t.msg > 0 && t.gen == 1 && t.poll > 0 && t.poll ≤ t.beat && t.beat < 1000*t.lease &&
    !t.revision.trimAscii.isEmpty && !t.intent.trimAscii.isEmpty)
  guard (FindingSource.stable (prompt t)).isSome
  return t

/-- Do not consume a one-shot attempt on a pre-project-binding store. -/
def takeSql := "select case when to_regprocedure('lung_engagement.project_route(uuid)') is not null then lung_engagement.take_finding(:'item'::uuid) end"

/-- Keep report text off the process argument list. The inline byte encoding
    is hex only. Identity and delivery numbers remain bound psql parameters. -/
def progressSql (review : Option String) : String :=
  let body := match review with
    | none => "null"
    | some text =>
      let hex := String.fromUTF8! (VbmJournal.hexOf text.toUTF8.toList).toByteArray
      "convert_from(decode('" ++ hex ++ "','hex'),'UTF8')::jsonb"
  "select lung_engagement.progress_finding(:'item'::uuid,:'msg'::bigint,:'gen'::int," ++ body ++ ")"

def credentialPath (dir : String) := dir ++ "/credential.key"

def command (runner dir : String) (ticket : Ticket) :=
  let fuse := Money.toDecimal ticket.maxPico
  let b := ticket.binding
  let source := match b.provider.credentialSource with
    | .scope _ => "scope" | .broker _ => "broker" | .login _ => "login"
  #["/usr/bin/env", "-i", "HOME=" ++ dir, "LUNG_HOME=" ++ dir, "LUNG_WORKDIR=" ++ dir,
    "LUNG_ALLOWANCE_USD=" ++ fuse, "LUNG_FUSE_USD=" ++ fuse,
    "LUNG_PROJECT_ID=" ++ b.project, "LUNG_MODEL_CLASS=" ++ b.route.modelClass.val,
    "LUNG_PROVIDER_REF=" ++ b.provider.ref.val, "LUNG_PROVIDER_KIND=" ++ b.provider.kind,
    "LUNG_CREDENTIAL_SOURCE=" ++ source, "LUNG_CREDENTIAL_REF=" ++ b.provider.credentialSource.ref.val,
    "LUNG_MODEL=" ++ b.route.modelId, "LUNG_BASE_URL=" ++ b.endpoint] ++
    (if b.provider.kind == "openrouter" then #["LUNG_CREDENTIAL_FILE=" ++ credentialPath dir] else #[]) ++
    #["LUNG_NO_PYTHON=1", "LUNG_JAIL_WORK_RO=1", "LUNG_JOURNAL=" ++ dir ++ "/review.j",
    "/bin/sh", "-c", "exec \"$@\" >/dev/null 2>&1", "sh", runner,
    "--no-orient", "--no-skills", "--reviewer", "--message-file", dir ++ "/request"]

/-- `docs/composable-engagements/ROADMAP.md` step 1, “a revision-bound finding”.
    The trusted reader must verify the complete signed journal, not an unsigned
    suffix. This checks that the assigned evidence was delivered, not its truth. -/
def eligible (exitCode : Option UInt32) (signature : Option (Nat × Nat))
    (assigned observed : String) : Bool :=
  exitCode == some 0 && signature.any (fun s => s.2 == 0) && assigned == observed

theorem bound (code sig a b) (h : eligible code sig a b = true) :
    code = some 0 ∧ (∃ n, sig = some (n, 0)) ∧ a = b := by
  cases sig <;> simp [eligible] at *
  exact ⟨h.1.1, ⟨_, Prod.ext rfl h.1.2⟩, h.2⟩

example : eligible (some 0) (some (3,0)) "fixture" "fixture" = true := by decide
example : eligible (some 0) (some (3,1)) "fixture" "fixture" = false := by decide

def report (t : Ticket) (code : Option UInt32) (entries : Array Entry) (sig : Option (Nat × Nat)) : Option String := do
  let es := entries.toList
  let first ← (ChatTrace.events es).head?
  let .user input := first.body | none
  guard (eligible code sig (prompt t) input)
  let review ← ReviewTool.reportedReview es
  let verdict := ReviewTool.verdictName (ReviewTool.verdictOfJournal es)
  guard (EngagementResult.accepts t.revision t.revision verdict review)
  let line ← (Json.parse (ReviewTool.verdictLine es)).toOption
  -- Internal transport only: the finish port sends the review, not `done`.
  return ((DispatchRunRead.reportJson ⟨.done [], none⟩).setObjVal! "review" line).compress

def finishBody (_ : Report) (body : Option Json) (_ : Nat) : String :=
  ((body.bind fun j => (j.getObjVal? "review").toOption).getD .null).compress

/-- L10: “missing telemetry cannot authorize work” (composable engagements,
    shared fleet). Require positive confirmation just before spawn and on each
    heartbeat. An unavailable renewal stops this worker rather than extending it. -/
def confirmed {ε : Type} : Except ε Bool → Bool
  | .ok true => true
  | _ => false

theorem confirmed_iff {ε : Type} (x : Except ε Bool) : confirmed x = true ↔ x = .ok true := by
  cases x with
  | error => simp [confirmed]
  | ok b => cases b <;> simp [confirmed]

example : confirmed (ε := String) (.ok true) = true ∧ confirmed (.error "unknown") = false := ⟨rfl,rfl⟩

def plan (args : List String) (runner : Option String) : Option (String × String) := do
  let [item] := args | none
  let some path := runner | none
  guard (!item.isEmpty && (System.FilePath.mk path).isAbsolute)
  return (item, path)

/-- No launch if the grant is missing, already consumed, expired or unreadable.
    A refused or uncertain finish is not a successful finding. -/
def run {m : Type → Type} [Monad m] (args : List String) (runner : Option String)
    (take : String → m (Except String String)) (now : m Nat)
    (launch : String → String → Ticket → m Bool) : m UInt32 := do
  let some (item,path) := plan args runner | return 2
  let .ok raw ← take item | return 3
  if raw.isEmpty then return 10
  let some t := decode raw | return 2
  if (← now) ≥ t.deadline then return 10
  return if ← launch item path t then 0 else 3

#guard Id.run (run (m := Id) ["i"] (some "/runner") (fun _ => .ok "") 0 (fun _ _ _ => true)) == 10

end LungSpec.DispatchFinding
