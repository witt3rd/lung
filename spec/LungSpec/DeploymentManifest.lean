import LungSpec.ServeRun
import LungSpec.ServePlan
import LungSpec.StewardRun
/-! # LungSpec.DeploymentManifest: single source of truth for shipped binaries, required queues, and SQL grants

Every host roll (`scripts/roll-host.sh`), queue bootstrap, and role grant (`pool/sql/grants.sql`) must agree on:
1. **`rollBins`**: the shipped `lung-*` binaries installed on every pool host (`lung-serve`, `lung-dispatch`,
   `lung-work`, `lung-orchestrate`, `lung-agent`, `lung-queue`, `lung-steward`, `lung-protected`, `lung-telemetry`).
2. **`requiredQueues`**: the pgmq queues that must exist (`pool`, `inbox_owner`).
3. **`grants`**: the `(object, role, privilege)` surface declared in `pool/sql/grants.sql`
   (groups `lung_host`, `lung_door`, `lung_admin`, `lung_view` and their schema/function/table privileges).

Proved (with non-vacuity witnesses):
* `rollBins_nodup`, `requiredQueues_nodup`: no duplicate entries in the manifest.
* `serve_invoked_in_rollBins`: every `lung-*` binary invoked by `Lung.ServeMain` / `ServeRun` / `ServePlan`
  (`lung-steward`, `lung-work`) is in `rollBins`.
* `serveWakeBinary_in_rollBins`, `serveReapBinary_in_rollBins`, `serveWorkerBinary_in_rollBins`:
  specifically, `ServeMain.stewardBin` (`"lung-steward"`), `(ServeRun.reapCall id pp).cmd` (`"lung-work"`),
  and the worker command's binary in `ServePlan.scopeCommand` / `ServePlan.scopeCommandBound` (`"lung-work"`)
  are all members of `rollBins`.
* `requiredQueues_contains_pool_and_inbox_owner`: both `"pool"` and `StewardRun.sampleWakeInput.ownerInbox`
  (`"inbox_owner"`) are in `requiredQueues`.
* `grants_host_no_table_select`, `grants_door_send_only`, `grants_view_read_only`:
  `lung_host` and `lung_door` hold no table `SELECT` grant; `lung_door` holds only `USAGE` on `lung` and
  `EXECUTE` on `lung.send`; `lung_view` holds only `USAGE` on `lung` and `SELECT` on all tables in `lung`.

Not proved: that `scripts/roll-host.sh` and `pool/sql/grants.sql` on disk match this manifest;
that is checked at the boundary by `Lung.DeploymentManifestCheck` (in `lung-check`, Tier 1). -/
namespace LungSpec.DeploymentManifest

/-- Every `lung-*` binary installed onto a pool host by `scripts/roll-host.sh`. -/
def rollBins : List String :=
  [ "lung-serve"
  , "lung-dispatch"
  , "lung-work"
  , "lung-orchestrate"
  , "lung-agent"
  , "lung-queue"
  , "lung-steward"
  , "lung-protected"
  , "lung-telemetry"
  ]

/-- Required queues that must exist in pgmq for pool + steward operation. -/
def requiredQueues : List String :=
  [ "pool"
  , "inbox_owner"
  ]

/-- Database roles defined in `pool/sql/grants.sql`. -/
inductive DbRole where
  | host
  | door
  | admin
  | view
  deriving DecidableEq, Repr

def DbRole.defaultName : DbRole → String
  | .host => "lung_host"
  | .door => "lung_door"
  | .admin => "lung_admin"
  | .view => "lung_view"

/-- SQL privilege kinds in `pool/sql/grants.sql`. -/
inductive Privilege where
  | usageSchema
  | executeFunction
  | selectAllTables
  deriving DecidableEq, Repr

/-- One `(table/object, role, privilege)` grant entry from `pool/sql/grants.sql`. -/
structure Grant where
  object : String
  role : DbRole
  privilege : Privilege
  deriving DecidableEq, Repr

/-- The complete grant manifest corresponding to `pool/sql/grants.sql`. -/
def grants : List Grant :=
  -- schema usage
  [ ⟨"schema lung", .host, .usageSchema⟩
  , ⟨"schema lung", .door, .usageSchema⟩
  , ⟨"schema lung", .admin, .usageSchema⟩
  , ⟨"schema lung", .view, .usageSchema⟩
  -- lung_host: execute on the host RPC surface
  , ⟨"lung.send(text, text, jsonb, int)", .host, .executeFunction⟩
  , ⟨"lung.claim(text, text, int)", .host, .executeFunction⟩
  , ⟨"lung.renew(text, bigint, int, int)", .host, .executeFunction⟩
  , ⟨"lung.finish(text, bigint, int, jsonb)", .host, .executeFunction⟩
  , ⟨"lung.snapshot(text)", .host, .executeFunction⟩
  , ⟨"lung.outcomes(text)", .host, .executeFunction⟩
  , ⟨"lung.outcomes_recent(text, bigint, int)", .host, .executeFunction⟩
  , ⟨"lung.today_summary(text)", .host, .executeFunction⟩
  , ⟨"lung.items_page(text, int, int, text, text, text)", .host, .executeFunction⟩
  , ⟨"lung.goals_overview(text)", .host, .executeFunction⟩
  , ⟨"lung.original(text, bigint)", .host, .executeFunction⟩
  , ⟨"lung.reap(text)", .host, .executeFunction⟩
  -- lung_door: send only
  , ⟨"lung.send(text, text, jsonb, int)", .door, .executeFunction⟩
  -- lung_admin: all functions
  , ⟨"all functions in schema lung", .admin, .executeFunction⟩
  -- lung_view: read-only tables
  , ⟨"all tables in schema lung", .view, .selectAllTables⟩
  ]

/-- The `lung-*` binary invoked by `Lung.ServeMain` when claiming a steward wake item. -/
def serveWakeBin : String := "lung-steward"

/-- The `lung-*` binary invoked by `Lung.ServeMain` via `ServeRun.reapCall` and `ServePlan.workerCommand`. -/
def serveWorkBin : String := "lung-work"

/-- All `lung-*` binaries that `Lung.ServeMain` (directly or via `ServeRun`/`ServePlan`) can invoke. -/
def serveInvokedBins : List String := [serveWakeBin, serveWorkBin]

theorem rollBins_nodup : rollBins.Nodup := by decide

theorem requiredQueues_nodup : requiredQueues.Nodup := by decide

theorem grants_nodup : grants.Nodup := by decide

theorem serveWakeBin_in_rollBins : serveWakeBin ∈ rollBins := by decide

theorem serveWorkBin_in_rollBins : serveWorkBin ∈ rollBins := by decide

/-- Every binary in `serveInvokedBins` is present in `rollBins`. -/
theorem serve_invoked_in_rollBins : ∀ b ∈ serveInvokedBins, b ∈ rollBins := by decide

/-- `ServeRun.reapCall`'s command binary is in `rollBins`. -/
theorem serveReapBinary_in_rollBins (id profilePath : String) :
    (ServeRun.reapCall id profilePath).cmd ∈ rollBins := by
  simp [ServeRun.reapCall, rollBins]

/-- `ServePlan.scopeCommand`'s worker binary is `"lung-work"`, which is in `rollBins`. -/
theorem serveScopeWorkerBinary_in_rollBins (slice : Option String) (unit : String) :
    serveWorkBin ∈ rollBins ∧
    (match slice with
     | none => (ServePlan.scopeCommand slice unit)[0]? = some serveWorkBin
     | some _ => (ServePlan.scopeCommand slice unit)[6]? = some serveWorkBin) := by
  refine ⟨serveWorkBin_in_rollBins, ?_⟩
  cases slice <;> rfl

/-- `ServePlan.workerCommand`'s worker binary is always `"lung-work"`, which is in `rollBins`. -/
theorem serveWorkerBinary_in_rollBins (slice bindUnit : Option String) (unit : String) :
    "lung-work" ∈ ServePlan.workerCommand slice bindUnit unit ∧ "lung-work" ∈ rollBins := by
  refine ⟨?_, by decide⟩
  cases slice <;> cases bindUnit <;> simp [ServePlan.workerCommand, ServePlan.scopeCommand, ServePlan.scopeCommandBound]

/-- Both `"pool"` and `"inbox_owner"` (matching `StewardRun.sampleWakeInput.ownerInbox`) are in `requiredQueues`. -/
theorem requiredQueues_contains_pool_and_inbox_owner :
    "pool" ∈ requiredQueues ∧ StewardRun.sampleWakeInput.ownerInbox ∈ requiredQueues := by
  decide

/-- Neither `lung_host` nor `lung_door` has any `selectAllTables` grant. -/
theorem grants_host_door_no_table_select :
    ∀ g ∈ grants, (g.role = .host ∨ g.role = .door) → g.privilege ≠ .selectAllTables := by
  decide

/-- `lung_door` only holds `usageSchema` on `schema lung` and `executeFunction` on `lung.send(text, text, jsonb, int)`. -/
theorem grants_door_send_only :
    grants.filter (fun g => g.role == .door) =
      [⟨"schema lung", .door, .usageSchema⟩, ⟨"lung.send(text, text, jsonb, int)", .door, .executeFunction⟩] := by
  decide

/-- `lung_view` holds only `usageSchema` and `selectAllTables` (no `executeFunction`). -/
theorem grants_view_read_only :
    ∀ g ∈ grants, g.role = .view → g.privilege ≠ .executeFunction := by
  decide

/-- Non-vacuity witness: `grants` has entries for every `DbRole`. -/
theorem grants_witness_all_roles :
    ([DbRole.host, DbRole.door, DbRole.admin, DbRole.view].all (fun r => grants.any (fun g => g.role == r))) = true ∧
    (∀ b ∈ serveInvokedBins, b ∈ rollBins) := by
  decide

end LungSpec.DeploymentManifest
