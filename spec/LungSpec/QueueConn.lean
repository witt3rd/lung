import LeanJson.Compat
import LungSpec.ServeRun
/-! # LungSpec.QueueConn: where the pool's queue lives, as host data

The queue's address was a literal in a script that ships in the repository (`pool/loop` exported one operator's host, port, database and role). It is the operator's DATA: the host profile (`$LUNG_HOST_PROFILE`, `~/.lung/host.json`)
carries `"queue": {"host": "...", "port": N, "db": "..."}`, and `LUNG_POOL_HOST`, `LUNG_POOL_PORT`, `LUNG_POOL_DB` and `LUNG_POOL_USER` in the environment take precedence when set (an empty value is unset). The role is
`h_<id>` from the profile's `id` unless `LUNG_POOL_USER` or the profile's `queue.user` (the FULL role name, verbatim: a managed pooler wants `ROLE.PROJECTREF`) says otherwise, in that order. The optional `queue.sslmode` (or `PGSSLMODE`, which wins) is one of
the libpq modes and is passed on as `PGSSLMODE`; absent in both, nothing is set and the connection is as it was; any other value is a refusal naming `queue.sslmode` (or `PGSSLMODE`). This builds the address from those two sources as a pure function and REFUSES, naming the key, when the host, the port or the database is in neither: there is no default
address, port or database name anywhere. The password is not here: the secret store is the operator's and stays a port (docs/pool-hosts.md). `Lung.PoolQueue.connFromProfile` reads the environment and the file and starts nothing else.

Proved, each beside a non-vacuity witness: `hostOf_env`, `portOf_env`, `dbOf_env`, `userOf_env` (the environment wins over any profile), `addrOf_env_wins` (all four set: the profile is never consulted), `hostOf_profile` and `portOf_profile`
(the profile alone is enough), `hostOf_refuses` and `portOf_refuses` and `dbOf_refuses` (in neither: a typed refusal naming the key), `portOf_env_not_number` (an environment port that is not a number is refused, not replaced by the profile's),
`userOf_default` (`h_<id>`), `clientEnv_address` and `clientEnv_refuses` (the client's environment carries the address, or the refusal's text), `profilePathOf_env` and `profilePathOf_default`, `userOf_refuses_no_id`, `addrOf_profile_alone` (a whole profile gives a whole address); the role and the mode of a managed queue: `userOf_profile` (the profile's role over `h_<id>`), `userOf_env_over_profile`
(the environment's over the profile's), `userOf_verbatim` (a dotted role with a suffix survives unchanged), `sslOf_env` and `sslOf_profile` and `sslOf_env_over_profile` (precedence), `sslOf_absent` (in neither: none), `sslOf_refuses_profile` and `sslOf_refuses_env` (an unknown mode is refused, the key named),
`clientEnv_no_ssl` (absent keys give today's environment byte for byte) and `clientEnv_ssl` (the chosen mode is the client's `PGSSLMODE`). -/
namespace LungSpec.QueueConn
open LeanJson.Compat

/-- The four environment variables, as read (`none`: unset). -/
structure Env where
  host : Option String := none
  port : Option String := none
  db : Option String := none
  user : Option String := none
  ssl : Option String := none
  deriving DecidableEq, Repr

/-- The queue's address and the role that connects to it. -/
structure Addr where
  host : String
  port : Nat
  db : String
  user : String
  deriving DecidableEq, Repr

/-- Why no address: the key that is in neither source, or is present with the wrong type, or an environment port that is not a number. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | notNumber (key : String)
  | badMode (key : String)
  deriving DecidableEq, Repr

/-- The libpq `sslmode` values. -/
def sslModes : List String := ["disable", "allow", "prefer", "require", "verify-ca", "verify-full"]

def Refusal.text : Refusal → String
  | .missing k => s!"the pool queue has no `{k}`: set it in the host profile or the environment"
  | .wrongType k => s!"the host profile's `{k}` is not of its type"
  | .notNumber k => s!"{k} is not a number"
  | .badMode k => s!"{k} is not a libpq sslmode (one of {sslModes})"

/-- An environment value, an empty one being unset. -/
def nonEmpty (o : Option String) : Option String := o.filter (· ≠ "")

/-- The profile text as JSON; text that is not JSON is `null` (no key is found in it). -/
def profileJson (text : String) : Json :=
  match Json.parse text with
  | .ok j => j
  | .error _ => Json.null

/-- A key of the profile's `queue` object, absent when the object or the key is, or the value is `null`. -/
def queueKey (prof : Json) (k : String) : Option Json :=
  match prof.getObjVal? "queue" with
  | .ok q =>
    match q.getObjVal? k with
    | .ok Json.null => none
    | .ok v => some v
    | .error _ => none
  | .error _ => none

def profStr (prof : Json) (k : String) : Except Refusal (Option String) :=
  match queueKey prof k with
  | none => .ok none
  | some v =>
    match v.getStr? with
    | .ok s => .ok (nonEmpty (some s))
    | .error _ => .error (.wrongType s!"queue.{k}")

def profNat (prof : Json) (k : String) : Except Refusal (Option Nat) :=
  match queueKey prof k with
  | none => .ok none
  | some v =>
    match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType s!"queue.{k}")

/-- The host: the environment's, else the profile's `queue.host`, else a refusal. -/
def hostOf (prof : Json) (e : Env) : Except Refusal String :=
  match nonEmpty e.host with
  | some h => .ok h
  | none =>
    match profStr prof "host" with
    | .error r => .error r
    | .ok (some h) => .ok h
    | .ok none => .error (.missing "queue.host")

/-- The port: the environment's (a number), else the profile's `queue.port`, else a refusal. -/
def portOf (prof : Json) (e : Env) : Except Refusal Nat :=
  match nonEmpty e.port with
  | some s =>
    match ServeRun.natOfText s with
    | some n => .ok n
    | none => .error (.notNumber "LUNG_POOL_PORT")
  | none =>
    match profNat prof "port" with
    | .error r => .error r
    | .ok (some n) => .ok n
    | .ok none => .error (.missing "queue.port")

/-- The database: the environment's, else the profile's `queue.db`, else a refusal. -/
def dbOf (prof : Json) (e : Env) : Except Refusal String :=
  match nonEmpty e.db with
  | some d => .ok d
  | none =>
    match profStr prof "db" with
    | .error r => .error r
    | .ok (some d) => .ok d
    | .ok none => .error (.missing "queue.db")

/-- The role: the environment's, else the profile's `queue.user` (verbatim), else `h_<id>` from the profile's `id`, else a refusal. -/
def userOf (prof : Json) (e : Env) : Except Refusal String :=
  match nonEmpty e.user with
  | some u => .ok u
  | none =>
    match profStr prof "user" with
    | .error r => .error r
    | .ok (some u) => .ok u
    | .ok none =>
      match prof.getObjVal? "id" with
      | .ok v =>
        match v.getStr? with
        | .ok id => if id = "" then .error (.missing "id") else .ok s!"h_{id}"
        | .error _ => .error (.wrongType "id")
      | .error _ => .error (.missing "id")

/-- The mode: the environment's `PGSSLMODE`, else the profile's `queue.sslmode`, else none (libpq's own default applies); a value that is not a libpq mode is refused, naming the key it came from. -/
def sslOf (prof : Json) (e : Env) : Except Refusal (Option String) :=
  match nonEmpty e.ssl with
  | some m => if sslModes.contains m then .ok (some m) else .error (.badMode "PGSSLMODE")
  | none =>
    match profStr prof "sslmode" with
    | .error r => .error r
    | .ok none => .ok none
    | .ok (some m) => if sslModes.contains m then .ok (some m) else .error (.badMode "queue.sslmode")

/-- **The address**: host, port, database and role, each from the environment else the profile, or the first refusal. -/
def addrOf (prof : Json) (e : Env) : Except Refusal Addr :=
  match hostOf prof e with
  | .error r => .error r
  | .ok host =>
    match portOf prof e with
    | .error r => .error r
    | .ok port =>
      match dbOf prof e with
      | .error r => .error r
      | .ok db =>
        match userOf prof e with
        | .error r => .error r
        | .ok user => .ok { host, port, db, user }

/-- What the connection reads besides the address, as the environment holds it: the connect timeout, whether a `PGPASSWORD` is set, the password file (`PGPASSFILE`) and the home. -/
structure Rest where
  timeout : Option String
  hasPassword : Bool
  passfile : Option String
  home : String

/-- The client's environment before the mode: `LC_ALL`, the address, the connect timeout and the password file. -/
def baseEnv (a : Addr) (r : Rest) : List (String × Option String) :=
  [("LC_ALL", some "C"), ("PGHOST", some a.host), ("PGPORT", some (toString a.port)), ("PGDATABASE", some a.db), ("PGUSER", some a.user),
    ("PGCONNECT_TIMEOUT", some ((nonEmpty r.timeout).getD "5")), ("PGPASSFILE", if r.hasPassword then none else some ((nonEmpty r.passfile).getD s!"{r.home}/pool.pgpass"))]

/-- **The client's environment** for a host profile and the five variables: `LC_ALL`, the address (`PGHOST`, `PGPORT`, `PGDATABASE`, `PGUSER`), the connect timeout (default 5 s: a hung connect is the harm it prevents, docs/limits.md) and the password file
(`$home/pool.pgpass` unless named; unset when `PGPASSWORD` is set), then `PGSSLMODE` only when a mode is chosen, or the first refusal as text. -/
def clientEnv (prof : Json) (hostE portE dbE userE sslE : Option String) (r : Rest) : Except String (List (String × Option String)) :=
  match addrOf prof { host := hostE, port := portE, db := dbE, user := userE } with
  | .error why => .error why.text
  | .ok a =>
    match sslOf prof { ssl := sslE } with
    | .error why => .error why.text
    | .ok none => .ok (baseEnv a r)
    | .ok (some m) => .ok (baseEnv a r ++ [("PGSSLMODE", some m)])

/-! ## The environment wins -/

theorem hostOf_env (prof : Json) (e : Env) (h : String) (hh : nonEmpty e.host = some h) : hostOf prof e = .ok h := by
  simp [hostOf, hh]

theorem portOf_env (prof : Json) (e : Env) (s : String) (n : Nat) (hs : nonEmpty e.port = some s) (hn : ServeRun.natOfText s = some n) : portOf prof e = .ok n := by
  simp [portOf, hs, hn]

theorem dbOf_env (prof : Json) (e : Env) (d : String) (hd : nonEmpty e.db = some d) : dbOf prof e = .ok d := by
  simp [dbOf, hd]

theorem userOf_env (prof : Json) (e : Env) (u : String) (hu : nonEmpty e.user = some u) : userOf prof e = .ok u := by
  simp [userOf, hu]

/-- The environment's role wins over the profile's `queue.user`. -/
theorem userOf_env_over_profile (prof : Json) (e : Env) (u : String) (hu : nonEmpty e.user = some u) : userOf prof e = .ok u := by
  simp [userOf, hu]

/-- The profile's `queue.user` is the role as written, over `h_<id>`. -/
theorem userOf_profile (prof : Json) (e : Env) (u : String) (he : nonEmpty e.user = none) (hp : profStr prof "user" = .ok (some u)) : userOf prof e = .ok u := by
  simp [userOf, he, hp]

theorem sslOf_env (prof : Json) (e : Env) (m : String) (he : nonEmpty e.ssl = some m) (hm : m ∈ sslModes) : sslOf prof e = .ok (some m) := by
  simp [sslOf, he, hm]

theorem sslOf_env_over_profile (prof : Json) (e : Env) (m : String) (he : nonEmpty e.ssl = some m) (hm : m ∈ sslModes) : sslOf prof e = .ok (some m) := by
  simp [sslOf, he, hm]

theorem sslOf_profile (prof : Json) (e : Env) (m : String) (he : nonEmpty e.ssl = none) (hp : profStr prof "sslmode" = .ok (some m)) (hm : m ∈ sslModes) : sslOf prof e = .ok (some m) := by
  simp [sslOf, he, hp, hm]

/-- In neither the environment nor the profile: no mode (libpq's own default applies). -/
theorem sslOf_absent (prof : Json) (e : Env) (he : nonEmpty e.ssl = none) (hp : profStr prof "sslmode" = .ok none) : sslOf prof e = .ok none := by
  simp [sslOf, he, hp]

/-- An unknown mode in the profile is refused, naming `queue.sslmode`. -/
theorem sslOf_refuses_profile (prof : Json) (e : Env) (m : String) (he : nonEmpty e.ssl = none) (hp : profStr prof "sslmode" = .ok (some m)) (hm : m ∉ sslModes) :
    sslOf prof e = .error (.badMode "queue.sslmode") := by
  simp [sslOf, he, hp, hm]

/-- An unknown mode in the environment is refused, naming `PGSSLMODE`; the profile's is not used in its place. -/
theorem sslOf_refuses_env (prof : Json) (e : Env) (m : String) (he : nonEmpty e.ssl = some m) (hm : m ∉ sslModes) : sslOf prof e = .error (.badMode "PGSSLMODE") := by
  simp [sslOf, he, hm]

/-- With all four set in the environment the profile is never consulted: any profile gives the same address. -/
theorem addrOf_env_wins (p q : Json) (e : Env) (h d u : String) (n : Nat) (s : String)
    (hh : nonEmpty e.host = some h) (hs : nonEmpty e.port = some s) (hn : ServeRun.natOfText s = some n) (hd : nonEmpty e.db = some d) (hu : nonEmpty e.user = some u) :
    addrOf p e = .ok { host := h, port := n, db := d, user := u } ∧ addrOf q e = .ok { host := h, port := n, db := d, user := u } := by
  simp [addrOf, hostOf_env _ _ h hh, portOf_env _ _ s n hs hn, dbOf_env _ _ d hd, userOf_env _ _ u hu]

/-! ## The profile alone, and neither -/

theorem hostOf_profile (prof : Json) (e : Env) (h : String) (he : nonEmpty e.host = none) (hp : profStr prof "host" = .ok (some h)) : hostOf prof e = .ok h := by
  simp [hostOf, he, hp]

theorem portOf_profile (prof : Json) (e : Env) (n : Nat) (he : nonEmpty e.port = none) (hp : profNat prof "port" = .ok (some n)) : portOf prof e = .ok n := by
  simp [portOf, he, hp]

theorem hostOf_refuses (prof : Json) (e : Env) (he : nonEmpty e.host = none) (hp : profStr prof "host" = .ok none) : hostOf prof e = .error (.missing "queue.host") := by
  simp [hostOf, he, hp]

theorem portOf_refuses (prof : Json) (e : Env) (he : nonEmpty e.port = none) (hp : profNat prof "port" = .ok none) : portOf prof e = .error (.missing "queue.port") := by
  simp [portOf, he, hp]

theorem dbOf_refuses (prof : Json) (e : Env) (he : nonEmpty e.db = none) (hp : profStr prof "db" = .ok none) : dbOf prof e = .error (.missing "queue.db") := by
  simp [dbOf, he, hp]

/-- An environment port that is not a number is refused: the profile's is not used in its place. -/
theorem portOf_env_not_number (prof : Json) (e : Env) (s : String) (hs : nonEmpty e.port = some s) (hn : ServeRun.natOfText s = none) : portOf prof e = .error (.notNumber "LUNG_POOL_PORT") := by
  simp [portOf, hs, hn]

/-- The role defaults to `h_<id>`. -/
theorem userOf_default (prof : Json) (e : Env) (id : String) (hu : nonEmpty e.user = none) (hpu : profStr prof "user" = .ok none) (hid : prof.getObjVal? "id" = .ok (Json.str id)) (hne : id ≠ "") :
    userOf prof e = .ok s!"h_{id}" := by
  simp [userOf, hu, hpu, hid, Json.getStr?, hne, pure, Except.pure]

theorem userOf_refuses_no_id (prof : Json) (e : Env) (hu : nonEmpty e.user = none) (hpu : profStr prof "user" = .ok none) (hid : ∃ m, prof.getObjVal? "id" = .error m) : userOf prof e = .error (.missing "id") := by
  obtain ⟨m, hm⟩ := hid
  simp [userOf, hu, hpu, hm]

theorem clientEnv_address (t : Json) (h p d u s : Option String) (r : Rest) (a : Addr) (m : Option String) (hh : addrOf t { host := h, port := p, db := d, user := u } = .ok a) (hs : sslOf t { ssl := s } = .ok m) :
    ∃ e, clientEnv t h p d u s r = .ok e ∧ e.lookup "PGHOST" = some (some a.host) ∧ e.lookup "PGPORT" = some (some (toString a.port)) ∧ e.lookup "PGDATABASE" = some (some a.db) ∧ e.lookup "PGUSER" = some (some a.user) := by
  cases m <;> simp [clientEnv, hh, hs, baseEnv, List.lookup]

theorem clientEnv_refuses (t : Json) (h p d u s : Option String) (r : Rest) (why : Refusal) (hh : addrOf t { host := h, port := p, db := d, user := u } = .error why) :
    clientEnv t h p d u s r = .error why.text := by
  simp [clientEnv, hh]

theorem clientEnv_refuses_ssl (t : Json) (h p d u s : Option String) (r : Rest) (a : Addr) (why : Refusal) (hh : addrOf t { host := h, port := p, db := d, user := u } = .ok a) (hs : sslOf t { ssl := s } = .error why) :
    clientEnv t h p d u s r = .error why.text := by
  simp [clientEnv, hh, hs]

/-- Absent keys give today's environment, byte for byte: no `PGSSLMODE`. -/
theorem clientEnv_no_ssl (t : Json) (h p d u s : Option String) (r : Rest) (a : Addr) (hh : addrOf t { host := h, port := p, db := d, user := u } = .ok a) (hs : sslOf t { ssl := s } = .ok none) :
    clientEnv t h p d u s r = .ok (baseEnv a r) := by
  simp [clientEnv, hh, hs]

/-- A chosen mode is the client's `PGSSLMODE`, after everything else. -/
theorem clientEnv_ssl (t : Json) (h p d u s : Option String) (r : Rest) (a : Addr) (m : String) (hh : addrOf t { host := h, port := p, db := d, user := u } = .ok a) (hs : sslOf t { ssl := s } = .ok (some m)) :
    clientEnv t h p d u s r = .ok (baseEnv a r ++ [("PGSSLMODE", some m)]) := by
  simp [clientEnv, hh, hs]

def qProfile : Json := Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "q"), ("port", 1), ("db", "d")])]

/-- A password in the environment unsets the password file; without one the default is `<home>/pool.pgpass`. -/
example : clientEnv qProfile none none none none none ⟨none, false, none, "/h"⟩
    = .ok [("LC_ALL", some "C"), ("PGHOST", some "q"), ("PGPORT", some "1"), ("PGDATABASE", some "d"), ("PGUSER", some "h_h1"), ("PGCONNECT_TIMEOUT", some "5"), ("PGPASSFILE", some "/h/pool.pgpass")] := rfl

example : clientEnv qProfile (some "e") (some "2") none none none ⟨some "9", true, none, "/h"⟩
    = .ok [("LC_ALL", some "C"), ("PGHOST", some "e"), ("PGPORT", some "2"), ("PGDATABASE", some "d"), ("PGUSER", some "h_h1"), ("PGCONNECT_TIMEOUT", some "9"), ("PGPASSFILE", none)] := rfl

example : clientEnv (Json.mkObj []) none none none none none ⟨none, false, none, "/h"⟩ = .error "the pool queue has no `queue.host`: set it in the host profile or the environment" := rfl

/-- The host profile's path: `LUNG_HOST_PROFILE` when set and not empty, else `<home>/host.json`. -/
def profilePathOf (envPath : Option String) (home : String) : String := (nonEmpty envPath).getD s!"{home}/host.json"

theorem profilePathOf_env (p home : String) (h : p ≠ "") : profilePathOf (some p) home = p := by
  have h' : nonEmpty (some p) = some p := by simp [nonEmpty, Option.filter, h]
  simp [profilePathOf, h']

theorem profilePathOf_default (home : String) : profilePathOf none home = s!"{home}/host.json" := rfl

example : profilePathOf (some "/p/host.json") "/h" = "/p/host.json" := profilePathOf_env _ _ (by decide)
example : profilePathOf (some "") "/h" = "/h/host.json" := by decide +kernel

/-! ## Witnesses -/

/-- A host profile as an operator writes it. -/
def witnessProfile : Json :=
  Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "queue.example"), ("port", 6000), ("db", "qdb")])]

example : addrOf witnessProfile {} = .ok { host := "queue.example", port := 6000, db := "qdb", user := "h_h1" } := rfl

/-- Non-vacuity of `*_env`: the environment over that profile. -/
example : addrOf witnessProfile { host := some "env.example", port := some "7000", db := some "edb", user := some "robot" } = .ok { host := "env.example", port := 7000, db := "edb", user := "robot" } := rfl

/-- Each source on its own key: the environment's port, the profile's host. -/
example : addrOf witnessProfile { port := some "7000" } = .ok { host := "queue.example", port := 7000, db := "qdb", user := "h_h1" } := rfl

/-- A profile with no `queue` and no environment: the host is named first. -/
example : addrOf (Json.mkObj [("id", "h1")]) {} = .error (.missing "queue.host") := rfl

example : addrOf (Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "q")])]) {} = .error (.missing "queue.port") := rfl

example : addrOf (Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "q"), ("port", 1)])]) {} = .error (.missing "queue.db") := rfl

example : addrOf (Json.mkObj [("queue", Json.mkObj [("host", "q"), ("port", 1), ("db", "d")])]) {} = .error (.missing "id") := rfl

example : addrOf (Json.mkObj [("queue", Json.mkObj [("host", "q"), ("port", "x"), ("db", "d")])]) {} = .error (.wrongType "queue.port") := rfl

example : addrOf witnessProfile { port := some "x" } = .error (.notNumber "LUNG_POOL_PORT") := rfl

example : addrOf Json.null {} = .error (.missing "queue.host") := rfl

example : nonEmpty (some "") = none ∧ nonEmpty (some "a") = some "a" := by decide

/-! ## A managed queue: the full role name and the mode -/

def managedProfile : Json :=
  Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "q"), ("port", 1), ("db", "d"), ("user", "app.abc123"), ("sslmode", "require")])]

/-- A dotted role with a suffix survives unchanged (the profile's `id` is not used), and the mode is the profile's. -/
theorem userOf_verbatim : userOf managedProfile {} = .ok "app.abc123" := rfl

/-- Non-vacuity of the precedence theorems: the environment over that profile, the profile over `h_<id>`, the mode from either source. -/
example : userOf managedProfile { user := some "robot" } = .ok "robot" := rfl
example : userOf qProfile {} = .ok "h_h1" := rfl
example : sslOf managedProfile {} = .ok (some "require") := rfl
example : sslOf managedProfile { ssl := some "verify-full" } = .ok (some "verify-full") := rfl
example : sslOf qProfile {} = .ok none := rfl
example : sslOf managedProfile { ssl := some "bogus" } = .error (.badMode "PGSSLMODE") := rfl
example : sslOf (Json.mkObj [("queue", Json.mkObj [("sslmode", "bogus")])]) {} = .error (.badMode "queue.sslmode") := rfl
example : (Refusal.badMode "queue.sslmode").text = "queue.sslmode is not a libpq sslmode (one of [disable, allow, prefer, require, verify-ca, verify-full])" := rfl
example : clientEnv managedProfile none none none none none ⟨none, true, none, "/h"⟩
    = .ok [("LC_ALL", some "C"), ("PGHOST", some "q"), ("PGPORT", some "1"), ("PGDATABASE", some "d"), ("PGUSER", some "app.abc123"), ("PGCONNECT_TIMEOUT", some "5"), ("PGPASSFILE", none), ("PGSSLMODE", some "require")] := rfl

/-- A whole profile alone gives a whole address. -/
theorem addrOf_profile_alone : ∃ a, addrOf witnessProfile {} = .ok a ∧ a.host = "queue.example" ∧ a.port = 6000 ∧ a.db = "qdb" ∧ a.user = "h_h1" :=
  ⟨⟨"queue.example", 6000, "qdb", "h_h1"⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The port is selected by the supervisor's connection contract, never queue data.
    Database workers use only the scoped routines; grants enforce the same boundary. -/
inductive Authority where
  | operatorProfile | enrolledWorker
  deriving DecidableEq, Repr

def Authority.schema : Authority → String
  | .operatorProfile => "lung"
  | .enrolledWorker => "lung_worker"

/-- Unknown admission status cannot open an enrolled worker. File-profile hosts
    retain compatibility with stores predating the capacity table. -/
def Authority.stopAdmission (a : Authority) (answer : Option String) : Bool :=
  match a with
  | .enrolledWorker => answer != some "f"
  | .operatorProfile => answer == some "t"

theorem enrolled_requires_clear (answer : Option String) :
    Authority.enrolledWorker.stopAdmission answer = false ↔ answer = some "f" := by
  simp [Authority.stopAdmission]

example : Authority.enrolledWorker.stopAdmission none = true ∧
    Authority.enrolledWorker.stopAdmission (some "f") = false ∧
    Authority.enrolledWorker.schema ≠ Authority.operatorProfile.schema := by decide

/-- Pool L10/L19 (vendor/vbm-dispatcher/VbmDispatcher/Pool.lean, pool/conformance.sh):
    a spent delivery cannot win another claim. Run the store's fenced reaper
    before dispatch selection, even when there is no selectable work (7858).
    Never send a global maintenance command through an enrolled worker. -/
def Authority.dispatchRead (a : Authority) (q snapshot : String) : String :=
  match a with
  | .operatorProfile => if q == "pool" then "select lung.reap(:'q') as reaped \\gset\n" ++ snapshot else snapshot
  | .enrolledWorker => snapshot

theorem scoped_dispatch_read (q snapshot : String) :
    Authority.enrolledWorker.dispatchRead q snapshot = snapshot := rfl

theorem pool_dispatch_reaps_first (snapshot : String) :
    Authority.operatorProfile.dispatchRead "pool" snapshot =
      "select lung.reap(:'q') as reaped \\gset\n" ++ snapshot := rfl

example : Authority.operatorProfile.dispatchRead "inbox" "read" = "read" := by decide

end LungSpec.QueueConn
