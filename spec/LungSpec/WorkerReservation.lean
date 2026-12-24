import LungSpec.WorkerFunding

/-! K: no launch from a balance snapshot. Only the receipt of a committed
    reservation for the current delivery authorizes the attempt. A lost receipt
    leaves the hold outstanding; the worker never self-certifies a refund. -/
namespace LungSpec.WorkerReservation
open LeanJson.Compat

structure Request where
  msg : Nat
  generation : Nat
  item : String
  host : String
  project : String
  provider : String
  model : String
  cls : String
  allowance : String
  pico : Nat
  deriving DecidableEq, Repr

def request (claim prof : Json) (id host project : String) (r : WorkSteps.ResolvedRoute) : Option Request := do
  let msg ← (claim.getObjValAs? Nat "msg").toOption
  let gen ← (claim.getObjValAs? Nat "gen").toOption
  let cfg ← (WorkProfile.profileOfClass prof (some r.cls)).toOption
  let exposure ← WorkPrompt.picoOfUsd cfg.fuseUsd
  guard (msg > 0 && gen > 0 && exposure > 0)
  return ⟨msg, gen, id, host, project, r.resolved.providerRef, r.route.model, r.cls,
          r.resolved.allowanceId, exposure⟩

def priorSql := "select lung_worker.prior_job(:'delivery'::jsonb)::text"
def startSql := "select lung_worker.start_job(:'delivery'::jsonb)"
def pinSql := "select lung_worker.pin_job(:'delivery'::jsonb,:'candidate')"
def sql : String := "select lung_worker.reserve_job_prepare(:'msg'::bigint, :'gen'::int, :'item', :'host', :'project', :'provider', :'model', :'class', :'allowance', :'pico'::numeric)::text"

def Request.vars (r : Request) : List (String × String) :=
  [("msg", toString r.msg), ("gen", toString r.generation), ("item", r.item), ("host", r.host),
   ("project", r.project), ("provider", r.provider), ("model", r.model), ("class", r.cls),
   ("allowance", r.allowance), ("pico", toString r.pico)]

def decode (raw : String) : Option Request := do
  let j ← (Json.parse raw).toOption
  let n := fun k => (j.getObjValAs? Nat k).toOption
  let s := fun k => (j.getObjValAs? String k).toOption
  return ⟨← n "msg", ← n "gen", ← s "item", ← s "host", ← s "project", ← s "provider",
    ← s "model", ← s "class", ← s "allowance", ← n "pico"⟩

def authorized (expected : Request) (receipt : Option Request) : Bool :=
  decide (receipt = some expected ∧ 0 < expected.pico)

theorem authorized_iff (expected : Request) (receipt : Option Request) :
    authorized expected receipt = true ↔ receipt = some expected ∧ 0 < expected.pico := by
  simp [authorized]

private def sample : Request := ⟨1, 2, "item", "host", "project", "provider", "model", "class", "a", 1⟩
example : authorized sample (some sample) = true ∧ authorized sample none = false ∧
    authorized sample (some {sample with generation := 1}) = false ∧
    authorized sample (some {sample with allowance := "other"}) = false := by decide +kernel

/-- USER_STORIES 1.2.2: before mint or launch consume a prepared grant once.
    An old receipt alone never authorizes a replacement. -/
def mayLaunch (r : Request) (receipt : Option Request) (consumed : Bool) : Bool :=
  authorized r receipt && consumed

theorem launch_iff (r : Request) (receipt : Option Request) (consumed : Bool) :
    mayLaunch r receipt consumed = true ↔ receipt = some r ∧ 0 < r.pico ∧ consumed = true := by
  simp [mayLaunch, authorized_iff, and_assoc]

example : mayLaunch sample (some sample) true && !mayLaunch sample (some sample) false := by decide +kernel

/-- The authenticated store has already checked the current claim and binding.
    `prepare` still requires a new fenced grant, never a bearer capability. -/
inductive Prior where
  | prepare (pending : Option Request)
  | observe (url target candidate : String)
  | uncertain
  deriving DecidableEq, Repr

def prior (raw : String) : Prior := Id.run do
  let .ok j := Json.parse raw | return .uncertain
  let field := fun k => (j.getObjValAs? String k).toOption
  match field "state" with
  | some "prepare" => return .prepare none
  | some "pending" =>
    let some pending := decode raw | return .uncertain
    return .prepare (some pending)
  | some "observe" =>
    let some url := field "url" | return .uncertain
    let some target := field "ref" | return .uncertain
    let some oid := field "oid" | return .uncertain
    if url.isEmpty || !target.startsWith "refs/heads/" || !(oid.length == 40 || oid.length == 64) ||
        !oid.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then return .uncertain
    return .observe url target oid
  | _ => return .uncertain

/-- Only a successful exact singleton Git ls-remote record counts. An absent,
    moved or unreachable ref is not permission to publish. -/
def observed (target candidate : String) (exit : UInt32) (stdout : String) : Bool :=
  exit == 0 && stdout == candidate ++ "\t" ++ target ++ "\n"

theorem observed_iff (target candidate : String) (exit : UInt32) (stdout : String) :
    observed target candidate exit stdout = true ↔ exit = 0 ∧ stdout = candidate ++ "\t" ++ target ++ "\n" := by
  simp [observed]

example : observed "refs/heads/main" "C" 0 "C\trefs/heads/main\n" &&
    !observed "refs/heads/main" "C" 0 "B\trefs/heads/main\n" := by decide +kernel

/-- A successful recovery observes a prior publication, not its price. -/
def recovered (oid : String) : Json := Json.mkObj [
  ("outcome", Json.mkObj [("outcome", .str "done"), ("citations", .arr #[])]),
  ("landed", .str oid), ("spent", .null), ("spentExact", .bool false), ("recovered", .bool true)]

/-- The ordinary acceptance gate is still necessary. The DB publication
    intent is an additional precondition, never a replacement approval. -/
def withIntent {m : Type → Type} [Monad m] {α : Type} (delivery : Option String)
    (pin : String → m Bool) (send refuse : m α) : m α := do
  match delivery with
  | none => send
  | some d => if ← pin d then send else refuse

theorem refused_no_send (d : String) (pin : String → Id Bool) (h : pin d = false) :
    withIntent (some d) pin (pure true) (pure false) = false := by
  simp [withIntent, bind, h, pure]

example : withIntent (m := Id) (some "d") (fun _ => false) true false = false := rfl
example : withIntent (m := Id) (some "d") (fun _ => true) true false = true := rfl

end LungSpec.WorkerReservation
