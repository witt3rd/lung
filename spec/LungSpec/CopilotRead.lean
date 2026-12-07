import LungSpec.CopilotLogin
/-! # LungSpec.CopilotRead: Copilot credential store and bearer orchestration (decision 0043)

`Lung.Copilot` saves, loads, refreshes, and imports GitHub Copilot OAuth logins over filesystem,
environment, clock, and token-exchange ports. The pure data rules live in `LungSpec.CopilotLogin`;
this module moves the monadic orchestration (`storePathM`, `saveM`, `loadM`, `bearerM`, `importFromPiM`),
the `CopilotHooks` bundle (`mkCopilotHooks`, `storePathH`, `saveH`, `loadH`, `bearerH`, `importFromPiH`),
and pure message/path/permission helpers (`noLoginMsg`, `parentDirOf`, `ownerOnlyRights`) into the
specification, so `Lung.Copilot` only binds `IO` ports.

* **`storePathM`**: resolves `LUNG_OAUTH_DIR`, `LUNG_HOME`, and `HOME`, and computes the profile's login path
  via `CopilotLogin.loginFile`, failing through `fail` on an invalid profile (`storePathM_bad`, `storePathM_const`).
* **`saveM`**: resolves the path, creates and restricts its parent directory (`0700`), creates an empty
  temporary file beside it via `CopilotLogin.tmpFile`, restricts the temporary file (`0600`) before writing
  the serialized `Login` JSON, and atomically renames it over the target (`saveM_eq`).
* **`loadM`**: resolves the path, returns `none` when absent (`loadM_missing`), reads and parses via
  `CopilotLogin.readLogin` when present (`loadM_ok`), and fails with `CopilotLogin.unreadableMsg` on
  unreadable content (`loadM_unreadable`).
* **`bearerM`**: loads the login (failing with `noLoginMsg` when absent, `bearerM_missing`), returns the
  cached `(tok, baseFor tok)` when `CopilotLogin.storedBearer` accepts it (`bearerM_cached`), or mints a
  fresh token, persists `Login.renew`, and returns `(tok, baseFor tok)` (`bearerM_minted`).
* **`importFromPiM`**: reads pi's auth file, extracts the refresh token via `CopilotLogin.piRefresh`, fails
  on error (`importFromPiM_error`), or saves `Login.fresh` (`importFromPiM_ok`).
* **`ioHooks` / `ioStorePath` / `ioSave` / `ioLoad` / `ioBearer` / `ioImportFromPi`**: concrete `IO` port
  bundle and wrappers parameterized by `nowMs : IO Nat`, so `Lung.Copilot` is pure `abbrev`s
  (`ioHooks_eq`, `ioStorePath_eq`, `ioSave_eq`, `ioLoad_eq`, `ioBearer_eq`, `ioImportFromPi_eq`).

What is **not** proved: that the OS filesystem permissions (`0700`/`0600`), atomic rename, clock, or
remote GitHub token exchange behave as specified (`impl/Lung/CopilotLoginCheck.lean` tests these at
the boundary).

incubating: none (specific to lung's Copilot OAuth credential store). -/
namespace LungSpec.CopilotRead
open LungSpec.CopilotLogin

/-- Refusal message when no Copilot login exists for `profile`. -/
def noLoginMsg (profile : String) : String :=
  s!"no copilot login for profile '{profile}'; run: lung-agent auth login"

/-- Parent directory of a file path, defaulting to `"."`. -/
def parentDirOf (path : System.FilePath) : System.FilePath :=
  path.parent.getD "."

theorem noLoginMsg_contains_profile (profile : String) :
    noLoginMsg profile = "no copilot login for profile '" ++ profile ++ "'; run: lung-agent auth login" := by
  simp [noLoginMsg, toString]

theorem parentDirOf_with_parent (dir name : String) :
    parentDirOf (System.FilePath.mk (dir ++ "/" ++ name)) =
      (System.FilePath.mk (dir ++ "/" ++ name)).parent.getD "." := rfl

example : noLoginMsg "default" = "no copilot login for profile 'default'; run: lung-agent auth login" := by decide
example : parentDirOf (System.FilePath.mk "/a/b.json") = System.FilePath.mk "/a" := by native_decide

/-- Resolve a profile's login path through environment lookup and error-raising ports. -/
def storePathM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String := none) : m System.FilePath := do
  let oauthDir ← getEnv "LUNG_OAUTH_DIR"
  let lungHome ← getEnv "LUNG_HOME"
  let home ← getEnv "HOME"
  match loginFile dir oauthDir lungHome home profile with
  | .ok p => pure (System.FilePath.mk p)
  | .error e => fail e

/-- Save a `Login` atomically: ensure owner-only parent dir, create empty temp file, restrict it, write JSON, rename. -/
def saveM {m : Type → Type} [Monad m]
    (storePath : String → Option String → m System.FilePath)
    (createDirAll : System.FilePath → m Unit)
    (setRights : System.FilePath → Bool → m Unit)
    (getPid : m Nat)
    (getNonce : m Nat)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (profile : String) (l : Login) (dir : Option String := none) : m Unit := do
  let path ← storePath profile dir
  let pdir := parentDirOf path
  createDirAll pdir
  setRights pdir true
  let pid ← getPid
  let nonce ← getNonce
  let tmp := System.FilePath.mk (tmpFile path.toString pid nonce)
  writeFile tmp ""
  setRights tmp false
  writeFile tmp (Login.toJson l).compress
  rename tmp path

/-- Load a `Login` if the file exists, failing with `unreadableMsg` if the file is malformed. -/
def loadM {m : Type → Type} [Monad m]
    (storePath : String → Option String → m System.FilePath)
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String := none) : m (Option Login) := do
  let path ← storePath profile dir
  if !(← pathExists path) then
    return none
  match readLogin (← readFile path) with
  | some l => pure (some l)
  | none => fail unreadableMsg

/-- Return `(bearer, apiBase)` from cache when still valid, or mint and save a new bearer. -/
def bearerM {m : Type → Type} [Monad m]
    (load : String → Option String → m (Option Login))
    (save : String → Login → Option String → m Unit)
    (nowMs : m Nat)
    (fail : {α : Type} → String → m α)
    (profile : String) (force : Bool := false) (mint : String → m (String × Nat))
    (dir : Option String := none) : m (String × String) := do
  match ← load profile dir with
  | none => fail (noLoginMsg profile)
  | some l =>
    let now ← nowMs
    match storedBearer force l now with
    | some tok => pure (tok, baseFor tok)
    | none =>
      let (tok, exp) ← mint l.refresh
      save profile (Login.renew l tok exp) dir
      pure (tok, baseFor tok)

/-- Import a GitHub refresh token from pi's `auth.json` and save it as a fresh `Login`. -/
def importFromPiM {m : Type → Type} [Monad m]
    (readFile : System.FilePath → m String)
    (save : String → Login → Option String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (path : String) (dir : Option String := none) : m Unit := do
  match piRefresh (← readFile (System.FilePath.mk path)) with
  | .ok refresh => save profile (Login.fresh refresh) dir
  | .error e => fail e

/-! ### Theorems and non-vacuity witnesses -/

theorem storePathM_bad {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String) (hp : validProfile profile = false) :
    storePathM getEnv fail profile dir =
      (do
        let _ ← getEnv "LUNG_OAUTH_DIR"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        fail badProfileMsg) := by
  simp [storePathM, loginFile_bad _ _ _ _ _ hp]

theorem storePathM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (oauthDir lungHome home : Option String)
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String)
    (hp : validProfile profile = true) :
    storePathM (m := m)
      (fun k => pure (if k == "LUNG_OAUTH_DIR" then oauthDir else if k == "LUNG_HOME" then lungHome else home))
      fail profile dir =
      pure (System.FilePath.mk (storeFileIn (dir.getD (storeDir oauthDir lungHome home)) profile)) := by
  simp [storePathM, loginFile, profileError, hp]

theorem saveM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (path : System.FilePath)
    (createDirAll : System.FilePath → m Unit)
    (setRights : System.FilePath → Bool → m Unit)
    (pid nonce : Nat)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (profile : String) (l : Login) (dir : Option String) :
    saveM (m := m) (fun _ _ => pure path) createDirAll setRights (pure pid) (pure nonce) writeFile rename profile l dir =
      (do
        let pdir := parentDirOf path
        createDirAll pdir
        setRights pdir true
        let tmp := System.FilePath.mk (tmpFile path.toString pid nonce)
        writeFile tmp ""
        setRights tmp false
        writeFile tmp (Login.toJson l).compress
        rename tmp path) := by
  simp [saveM]

theorem loadM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (storePath : String → Option String → m System.FilePath)
    (readFile : System.FilePath → m String)
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String) :
    loadM storePath (fun _ => pure false) readFile fail profile dir =
      (do
        let _ ← storePath profile dir
        pure none) := by
  simp [loadM]

theorem loadM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (path : System.FilePath) (raw : String) (l : Login)
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String)
    (h : readLogin raw = some l) :
    loadM (m := m) (fun _ _ => pure path) (fun _ => pure true) (fun _ => pure raw) fail profile dir =
      pure (some l) := by
  simp [loadM, h]

theorem loadM_unreadable {m : Type → Type} [Monad m] [LawfulMonad m]
    (path : System.FilePath) (raw : String)
    (fail : {α : Type} → String → m α)
    (profile : String) (dir : Option String)
    (h : readLogin raw = none) :
    loadM (m := m) (fun _ _ => pure path) (fun _ => pure true) (fun _ => pure raw) fail profile dir =
      fail unreadableMsg := by
  simp [loadM, h]

theorem bearerM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (save : String → Login → Option String → m Unit)
    (nowMs : m Nat)
    (fail : {α : Type} → String → m α)
    (profile : String) (force : Bool) (mint : String → m (String × Nat))
    (dir : Option String) :
    bearerM (fun _ _ => pure none) save nowMs fail profile force mint dir =
      fail (noLoginMsg profile) := by
  simp [bearerM]

theorem bearerM_cached {m : Type → Type} [Monad m] [LawfulMonad m]
    (l : Login) (now : Nat)
    (save : String → Login → Option String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (force : Bool) (mint : String → m (String × Nat))
    (dir : Option String)
    (h : useStored force l now = true) :
    bearerM (fun _ _ => pure (some l)) save (pure now) fail profile force mint dir =
      pure (l.access, baseFor l.access) := by
  simp [bearerM, storedBearer, h]

theorem bearerM_minted {m : Type → Type} [Monad m] [LawfulMonad m]
    (l : Login) (now : Nat) (tok : String) (exp : Nat)
    (save : String → Login → Option String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (force : Bool)
    (dir : Option String)
    (h : useStored force l now = false) :
    bearerM (fun _ _ => pure (some l)) save (pure now) fail profile force (fun _ => pure (tok, exp)) dir =
      (do
        save profile (Login.renew l tok exp) dir
        pure (tok, baseFor tok)) := by
  simp [bearerM, storedBearer, h]

theorem importFromPiM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (raw refresh : String)
    (save : String → Login → Option String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile path : String) (dir : Option String)
    (h : piRefresh raw = .ok refresh) :
    importFromPiM (fun _ => pure raw) save fail profile path dir =
      save profile (Login.fresh refresh) dir := by
  simp [importFromPiM, h]

theorem importFromPiM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (raw err : String)
    (save : String → Login → Option String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile path : String) (dir : Option String)
    (h : piRefresh raw = .error err) :
    importFromPiM (fun _ => pure raw) save fail profile path dir =
      fail err := by
  simp [importFromPiM, h]

/-! ### Non-vacuity witnesses -/

example :
    storePathM (m := Except String)
      (fun k => pure (if k == "LUNG_OAUTH_DIR" then some "/o" else if k == "LUNG_HOME" then none else none))
      (fun e => .error e) "p" none =
      .ok (System.FilePath.mk "/o/github-copilot--p.json") := by
  rw [storePathM_const (m := Except String) (some "/o") none none _ "p" none (by native_decide)]
  rfl

example :
    storePathM (m := Except String) (fun _ => pure none) (fun e => .error e) "../x" none =
      .error badProfileMsg := by
  rw [storePathM_bad (m := Except String) _ _ "../x" none (by native_decide)]
  rfl

example :
    loadM (m := Except String) (fun _ _ => pure (System.FilePath.mk "/o/p.json"))
      (fun _ => pure false) (fun _ => pure "") (fun e => .error e) "p" none =
      .ok none := by
  rw [loadM_missing (m := Except String)]
  rfl

example :
    let l : Login := { refresh := "gh", access := "", expires := 0 }
    loadM (m := Except String) (fun _ _ => pure (System.FilePath.mk "/o/p.json"))
      (fun _ => pure true) (fun _ => pure (Login.toJson l).compress) (fun e => .error e) "p" none =
      .ok (some l) := by
  intro l
  have h : readLogin (Login.toJson l).compress = some l := by native_decide
  exact loadM_ok (m := Except String) (System.FilePath.mk "/o/p.json") (Login.toJson l).compress l _ "p" none h

example :
    loadM (m := Except String) (fun _ _ => pure (System.FilePath.mk "/o/p.json"))
      (fun _ => pure true) (fun _ => pure "not json") (fun e => .error e) "p" none =
      .error unreadableMsg := by
  have h : readLogin "not json" = none := by native_decide
  exact loadM_unreadable (m := Except String) (System.FilePath.mk "/o/p.json") "not json" _ "p" none h

example :
    bearerM (m := Except String) (fun _ _ => pure none) (fun _ _ _ => pure ())
      (pure 0) (fun e => .error e) "p" false (fun _ => pure ("t", 1)) none =
      .error (noLoginMsg "p") := by
  exact bearerM_missing (m := Except String) _ _ _ "p" false _ none

example :
    let l : Login := { refresh := "gh", access := "cached", expires := 100 }
    bearerM (m := Except String) (fun _ _ => pure (some l)) (fun _ _ _ => pure ())
      (pure 50) (fun e => .error e) "p" false (fun _ => pure ("fresh", 200)) none =
      .ok ("cached", defaultBase) := by
  intro l
  have h : useStored false l 50 = true := by decide
  rw [bearerM_cached (m := Except String) l 50 _ _ "p" false _ none h]
  have hb : baseFor "cached" = defaultBase := by native_decide
  rw [hb]
  rfl

example :
    let l : Login := { refresh := "gh", access := "old", expires := 10 }
    bearerM (m := Except String) (fun _ _ => pure (some l)) (fun _ _ _ => pure ())
      (pure 50) (fun e => .error e) "p" false (fun _ => pure ("fresh", 200)) none =
      .ok ("fresh", defaultBase) := by
  intro l
  have h : useStored false l 50 = false := by decide
  rw [bearerM_minted (m := Except String) l 50 "fresh" 200 _ _ "p" false none h]
  have hb : baseFor "fresh" = defaultBase := by native_decide
  simp [hb, pure, Except.pure, bind, Except.bind]

example :
    importFromPiM (m := Except String) (fun _ => pure "{\"github-copilot\":{\"refresh\":\"pi-tok\"}}")
      (fun _ _ _ => pure ()) (fun e => .error e) "p" "/tmp/pi.json" none =
      .ok () := by
  have h : piRefresh "{\"github-copilot\":{\"refresh\":\"pi-tok\"}}" = .ok "pi-tok" := by
    have h1 : (match piRefresh "{\"github-copilot\":{\"refresh\":\"pi-tok\"}}" with | .ok s => s == "pi-tok" | _ => false) = true := by native_decide
    revert h1
    cases piRefresh "{\"github-copilot\":{\"refresh\":\"pi-tok\"}}" <;> simp
  exact importFromPiM_ok (m := Except String) _ "pi-tok" _ _ "p" "/tmp/pi.json" none h

example :
    importFromPiM (m := Except String) (fun _ => pure "{}")
      (fun _ _ _ => pure ()) (fun e => .error e) "p" "/tmp/pi.json" none =
      .error "pi has no github-copilot login" := by
  have h : piRefresh "{}" = .error "pi has no github-copilot login" := by
    have h1 : (match piRefresh "{}" with | .error e => e == "pi has no github-copilot login" | _ => false) = true := by native_decide
    revert h1
    cases piRefresh "{}" <;> simp
  exact importFromPiM_error (m := Except String) _ _ _ _ "p" "/tmp/pi.json" none h

/-! ### Hook-bundle wrappers (`CopilotHooks`) -/

/-- Owner-only POSIX rights (`0700` for a directory, `0600` for a file). -/
def ownerOnlyRights (dir : Bool) : IO.FileRight :=
  { user := { read := true, write := true, execution := dir } }

theorem ownerOnlyRights_dir :
    ownerOnlyRights true = { user := { read := true, write := true, execution := true } } := rfl

theorem ownerOnlyRights_file :
    ownerOnlyRights false = { user := { read := true, write := true, execution := false } } := rfl

example : (ownerOnlyRights true).user.execution = true := by decide
example : (ownerOnlyRights false).user.execution = false := by decide

/-- Port bundle for `Lung.Copilot` credential-store and bearer operations, decoupling `impl/`
from building wrapper lambdas around `storePathM`, `saveM`, `loadM`, `bearerM`, and `importFromPiM`. -/
structure CopilotHooks (m : Type → Type) where
  getEnv          : String → m (Option String)
  createDirAll    : System.FilePath → m Unit
  setAccessRights : System.FilePath → IO.FileRight → m Unit
  getPid          : m UInt32
  monoNanosNow    : m Nat
  writeFile       : System.FilePath → String → m Unit
  rename          : System.FilePath → System.FilePath → m Unit
  pathExists      : System.FilePath → m Bool
  readFile        : System.FilePath → m String
  nowMs           : m Nat
  fail            : {α : Type} → String → m α

/-- Build a `CopilotHooks m` from raw `BaseIO`/`IO`-style primitives without wrapper lambdas in `impl/`. -/
def mkCopilotHooks {m base : Type → Type} {ε : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (createDirAll : System.FilePath → m Unit)
    (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (getPid : base UInt32)
    (monoNanosNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (pathExists : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (nowMs : m Nat)
    (mkErr : String → ε) : CopilotHooks m where
  getEnv := fun k => liftM (getEnv k)
  createDirAll := createDirAll
  setAccessRights := setAccessRights
  getPid := liftM getPid
  monoNanosNow := liftM monoNanosNow
  writeFile := writeFile
  rename := rename
  pathExists := fun p => liftM (pathExists p)
  readFile := readFile
  nowMs := nowMs
  fail := fun msg => throw (mkErr msg)

/-- Hook-bundled `storePathM`. -/
def storePathH {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (dir : Option String := none) : m System.FilePath :=
  storePathM h.getEnv h.fail profile dir

/-- Hook-bundled `saveM`, binding `storePathH`, `ownerOnlyRights`, `UInt32.toNat <$> h.getPid`, and `h.monoNanosNow`. -/
def saveH {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (l : Login) (dir : Option String := none) : m Unit :=
  saveM (fun p d => storePathH h p d) h.createDirAll
    (fun p isDir => h.setAccessRights p (ownerOnlyRights isDir))
    (UInt32.toNat <$> h.getPid) h.monoNanosNow h.writeFile h.rename profile l dir

/-- Hook-bundled `loadM`. -/
def loadH {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (dir : Option String := none) : m (Option Login) :=
  loadM (fun p d => storePathH h p d) h.pathExists h.readFile h.fail profile dir

/-- Hook-bundled `bearerM`. -/
def bearerH {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (force : Bool := false) (mint : String → m (String × Nat))
    (dir : Option String := none) : m (String × String) :=
  bearerM (fun p d => loadH h p d) (fun p l d => saveH h p l d) h.nowMs h.fail profile force mint dir

/-- Hook-bundled `importFromPiM`. -/
def importFromPiH {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (path : String) (dir : Option String := none) : m Unit :=
  importFromPiM h.readFile (fun p l d => saveH h p l d) h.fail profile path dir

/-! ### Hook-bundle theorems and non-vacuity witnesses -/

theorem storePathH_eq {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (dir : Option String) :
    storePathH h profile dir = storePathM h.getEnv h.fail profile dir := rfl

theorem saveH_eq {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (l : Login) (dir : Option String) :
    saveH h profile l dir =
      saveM (fun p d => storePathH h p d) h.createDirAll
        (fun p isDir => h.setAccessRights p (ownerOnlyRights isDir))
        (UInt32.toNat <$> h.getPid) h.monoNanosNow h.writeFile h.rename profile l dir := rfl

theorem loadH_eq {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (dir : Option String) :
    loadH h profile dir = loadM (fun p d => storePathH h p d) h.pathExists h.readFile h.fail profile dir := rfl

theorem bearerH_eq {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile : String) (force : Bool) (mint : String → m (String × Nat)) (dir : Option String) :
    bearerH h profile force mint dir =
      bearerM (fun p d => loadH h p d) (fun p l d => saveH h p l d) h.nowMs h.fail profile force mint dir := rfl

theorem importFromPiH_eq {m : Type → Type} [Monad m] (h : CopilotHooks m)
    (profile path : String) (dir : Option String) :
    importFromPiH h profile path dir =
      importFromPiM h.readFile (fun p l d => saveH h p l d) h.fail profile path dir := rfl

theorem mkCopilotHooks_getEnv {m base : Type → Type} {ε : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (createDirAll : System.FilePath → m Unit)
    (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (getPid : base UInt32) (monoNanosNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (pathExists : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (nowMs : m Nat) (mkErr : String → ε) (k : String) :
    (mkCopilotHooks getEnv createDirAll setAccessRights getPid monoNanosNow
      writeFile rename pathExists readFile nowMs mkErr).getEnv k = liftM (getEnv k) := rfl

theorem mkCopilotHooks_fail {m base : Type → Type} {ε : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (createDirAll : System.FilePath → m Unit)
    (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (getPid : base UInt32) (monoNanosNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (rename : System.FilePath → System.FilePath → m Unit)
    (pathExists : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (nowMs : m Nat) (mkErr : String → ε) {α : Type} (msg : String) :
    (mkCopilotHooks getEnv createDirAll setAccessRights getPid monoNanosNow
      writeFile rename pathExists readFile nowMs mkErr).fail (α := α) msg = throw (mkErr msg) := rfl

private def sampleCopilotHooks (oauthDir : Option String) (existsVal : Bool) (raw : String) (now : Nat) :
    CopilotHooks (Except String) :=
  mkCopilotHooks (m := Except String) (base := Id)
    (fun k => if k == "LUNG_OAUTH_DIR" then oauthDir else none)
    (fun _ => pure ())
    (fun _ _ => pure ())
    1234
    5678
    (fun _ _ => pure ())
    (fun _ _ => pure ())
    (fun _ => existsVal)
    (fun _ => pure raw)
    (pure now)
    id

example :
    storePathH (sampleCopilotHooks (some "/o") false "" 0) "p" none =
      .ok (System.FilePath.mk "/o/github-copilot--p.json") := by
  rw [storePathH_eq]
  have h : (sampleCopilotHooks (some "/o") false "" 0).getEnv =
      (fun k => pure (if k == "LUNG_OAUTH_DIR" then some "/o" else if k == "LUNG_HOME" then none else none)) := by
    funext k
    simp [sampleCopilotHooks, mkCopilotHooks, pure, Except.pure, liftM, monadLift, Id.run]
  simp only [h]
  rw [storePathM_const (m := Except String) (some "/o") none none _ "p" none (by native_decide)]
  rfl

example :
    (match saveH (sampleCopilotHooks (some "/o") false "" 0) "p" { refresh := "gh", access := "", expires := 0 } none with
      | .ok () => true | .error _ => false) = true := by
  native_decide

example :
    (match loadH (sampleCopilotHooks (some "/o") false "" 0) "p" none with
      | .ok none => true | _ => false) = true := by
  native_decide

example :
    (match bearerH (sampleCopilotHooks (some "/o") false "" 0) "p" false (fun _ => pure ("t", 1)) none with
      | .error e => e == noLoginMsg "p" | .ok _ => false) = true := by
  native_decide

example :
    let raw := (Login.toJson { refresh := "gh", access := "cached", expires := 100 }).compress
    (match bearerH (sampleCopilotHooks (some "/o") true raw 50) "p" false (fun _ => pure ("fresh", 200)) none with
      | .ok r => r == ("cached", defaultBase) | .error _ => false) = true := by
  native_decide

example :
    (match importFromPiH (sampleCopilotHooks (some "/o") false "{\"github-copilot\":{\"refresh\":\"pi-tok\"}}" 0)
        "p" "/tmp/pi.json" none with
      | .ok () => true | .error _ => false) = true := by
  native_decide

/-! ### Concrete `IO` port bundle and wrappers (`ioHooks`, `ioStorePath`, `ioSave`, `ioLoad`, `ioBearer`, `ioImportFromPi`) -/

/-- Concrete `IO` `CopilotHooks` over the supplied `nowMs : IO Nat` clock port. -/
def ioHooks (nowMs : IO Nat) : CopilotHooks IO :=
  mkCopilotHooks
    IO.getEnv IO.FS.createDirAll IO.setAccessRights IO.Process.getPID IO.monoNanosNow
    IO.FS.writeFile IO.FS.rename System.FilePath.pathExists IO.FS.readFile nowMs IO.userError

/-- Concrete `IO` `storePathH` over `ioHooks nowMs`. -/
def ioStorePath (nowMs : IO Nat) (profile : String) (dir : Option String := none) : IO System.FilePath :=
  storePathH (ioHooks nowMs) profile dir

/-- Concrete `IO` `saveH` over `ioHooks nowMs`. -/
def ioSave (nowMs : IO Nat) (profile : String) (l : Login) (dir : Option String := none) : IO Unit :=
  saveH (ioHooks nowMs) profile l dir

/-- Concrete `IO` `loadH` over `ioHooks nowMs`. -/
def ioLoad (nowMs : IO Nat) (profile : String) (dir : Option String := none) : IO (Option Login) :=
  loadH (ioHooks nowMs) profile dir

/-- Concrete `IO` `bearerH` over `ioHooks nowMs`. -/
def ioBearer (nowMs : IO Nat) (profile : String) (force : Bool := false)
    (mint : String → IO (String × Nat)) (dir : Option String := none) : IO (String × String) :=
  bearerH (ioHooks nowMs) profile force mint dir

/-- Concrete `IO` `importFromPiH` over `ioHooks nowMs`. -/
def ioImportFromPi (nowMs : IO Nat) (profile : String) (path : String) (dir : Option String := none) : IO Unit :=
  importFromPiH (ioHooks nowMs) profile path dir

theorem ioHooks_eq (nowMs : IO Nat) :
    ioHooks nowMs =
      mkCopilotHooks
        IO.getEnv IO.FS.createDirAll IO.setAccessRights IO.Process.getPID IO.monoNanosNow
        IO.FS.writeFile IO.FS.rename System.FilePath.pathExists IO.FS.readFile nowMs IO.userError := rfl

theorem ioHooks_nowMs (nowMs : IO Nat) :
    (ioHooks nowMs).nowMs = nowMs := rfl

theorem ioStorePath_eq (nowMs : IO Nat) (profile : String) (dir : Option String) :
    ioStorePath nowMs profile dir = storePathH (ioHooks nowMs) profile dir := rfl

theorem ioSave_eq (nowMs : IO Nat) (profile : String) (l : Login) (dir : Option String) :
    ioSave nowMs profile l dir = saveH (ioHooks nowMs) profile l dir := rfl

theorem ioLoad_eq (nowMs : IO Nat) (profile : String) (dir : Option String) :
    ioLoad nowMs profile dir = loadH (ioHooks nowMs) profile dir := rfl

theorem ioBearer_eq (nowMs : IO Nat) (profile : String) (force : Bool)
    (mint : String → IO (String × Nat)) (dir : Option String) :
    ioBearer nowMs profile force mint dir = bearerH (ioHooks nowMs) profile force mint dir := rfl

theorem ioImportFromPi_eq (nowMs : IO Nat) (profile path : String) (dir : Option String) :
    ioImportFromPi nowMs profile path dir = importFromPiH (ioHooks nowMs) profile path dir := rfl

/-- Non-vacuity witness: `ioHooks_nowMs`, `ioStorePath_eq`, `ioSave_eq`, `ioLoad_eq`, `ioBearer_eq`,
and `ioImportFromPi_eq` hold for a concrete `nowMs` clock port. -/
example :
    let clk : IO Nat := pure 12345
    (ioHooks clk).nowMs = clk ∧
    ioStorePath clk "default" none = storePathH (ioHooks clk) "default" none ∧
    ioSave clk "default" (Login.fresh "gh") none = saveH (ioHooks clk) "default" (Login.fresh "gh") none ∧
    ioLoad clk "default" none = loadH (ioHooks clk) "default" none ∧
    ioBearer clk "default" false (fun _ => pure ("tok", 999)) none =
      bearerH (ioHooks clk) "default" false (fun _ => pure ("tok", 999)) none ∧
    ioImportFromPi clk "default" "/tmp/pi.json" none =
      importFromPiH (ioHooks clk) "default" "/tmp/pi.json" none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end LungSpec.CopilotRead
