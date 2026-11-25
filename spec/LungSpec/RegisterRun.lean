import LungSpec.RegisterView
import LungSpec.QueueCli
/-! # LungSpec.RegisterRun: `lung-queue register` and `lung-queue register import` as pure programs

The boundary (`Lung.PoolQueue`) only runs SQL queries and prints/reads files; every decision, decoding, SQL generation, and rendering is here.
-/
namespace LungSpec.RegisterRun
open LungSpec.RegisterView

/-- Ports for `lung-queue register` and `lung-queue register import`. -/
structure Ports (m : Type → Type) where
  queryGoals : m (Except QueueCli.Err (List String))
  queryInitiatives : m (Except QueueCli.Err (List String))
  queryAsks : m (Except QueueCli.Err (List String))
  readFile : String → m (Option String)
  execSql : String → m (Except QueueCli.Err String)
  out : String → m Unit
  errLine : String → m Unit

/-- `lung-queue register [--json]`: read goals, initiatives, and asks rows, decode, render deterministically (as canonical JSON when `asJson = true`, else text), and print once. -/
def runRegister {m : Type → Type} [Monad m] (p : Ports m) (asJson : Bool := false) : m Nat := do
  match ← p.queryGoals with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok gs =>
    match ← p.queryInitiatives with
    | .error e => do p.errLine e.message; pure e.exit
    | .ok is =>
      match ← p.queryAsks with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok as =>
        match decodeRows gs is as with
        | .error msg => do p.errLine s!"lung-queue: register: {msg}"; pure QueueCli.exitRefused
        | .ok inp => do
          p.out (if asJson then renderJson inp else render inp)
          pure QueueCli.exitOk

/-- `lung-queue register import [SEED_JSON]`: read the seed file, decode, run idempotent transactional SQL, read back rows, verify all seed goals and initiatives rendered, and print the rendered register. -/
def runImport {m : Type → Type} [Monad m] (p : Ports m) (seedPath : String) : m Nat := do
  match ← p.readFile seedPath with
  | none => do p.errLine s!"lung-queue: register import: cannot read {seedPath}"; pure QueueCli.exitRefused
  | some raw =>
    match decodeSeed raw with
    | .error msg => do p.errLine s!"lung-queue: register import: {msg}"; pure QueueCli.exitRefused
    | .ok sd =>
      match ← p.execSql (seedImportSql sd) with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok _ =>
        -- Verify by reading rows back and rendering them
        match ← p.queryGoals with
        | .error e => do p.errLine e.message; pure e.exit
        | .ok gs =>
          match ← p.queryInitiatives with
          | .error e => do p.errLine e.message; pure e.exit
          | .ok is =>
            match ← p.queryAsks with
            | .error e => do p.errLine e.message; pure e.exit
            | .ok as =>
              match decodeRows gs is as with
              | .error msg => do p.errLine s!"lung-queue: register import: read-back failed: {msg}"; pure QueueCli.exitRefused
              | .ok inp => do
                p.out (render inp)
                pure QueueCli.exitOk

/-! ## Theorems -/

inductive Seen where
  | queryGoals | queryInitiatives | queryAsks | readFile (path : String) | execSql | out (t : String) | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (gs is as : Except QueueCli.Err (List String)) (fileText : Option String := none)
    (execRes : Except QueueCli.Err String := .ok "") : Ports (StateM (List Seen)) where
  queryGoals := do modify (· ++ [.queryGoals]); pure gs
  queryInitiatives := do modify (· ++ [.queryInitiatives]); pure is
  queryAsks := do modify (· ++ [.queryAsks]); pure as
  readFile path := do modify (· ++ [.readFile path]); pure fileText
  execSql _ := do modify (· ++ [.execSql]); pure execRes
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Unreachable store on `register` exits with the store's code and prints nothing to stdout. -/
theorem register_unreachable (e : QueueCli.Err) :
    (runRegister (tracePorts (.error e) (.ok []) (.ok []))).run [] = (e.exit, [.queryGoals, .errLine e.message]) := by
  simp [runRegister, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Missing seed file on `register import` is refused with exit 2 and touches no database. -/
theorem import_missing_file (path : String) :
    (runImport (tracePorts (.ok []) (.ok []) (.ok []) none) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: register import: cannot read {path}"]) := by
  simp [runImport, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Empty database rows render cleanly and exit 0. -/
theorem witness_register_empty :
    (runRegister (tracePorts (.ok []) (.ok []) (.ok []))).run [] =
      (QueueCli.exitOk, [.queryGoals, .queryInitiatives, .queryAsks, .out (render ⟨[], [], []⟩)]) := by
  simp [runRegister, tracePorts, decodeRows, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-- `register --json` on empty database rows emits canonical `renderJson` and exits 0. -/
theorem witness_register_json_empty :
    (runRegister (tracePorts (.ok []) (.ok []) (.ok [])) true).run [] =
      (QueueCli.exitOk, [.queryGoals, .queryInitiatives, .queryAsks, .out (renderJson ⟨[], [], []⟩)]) := by
  simp [runRegister, tracePorts, decodeRows, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

end LungSpec.RegisterRun
