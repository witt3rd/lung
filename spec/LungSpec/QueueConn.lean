import Lean.Data.Json
import LungSpec.ServeRun
/-! # LungSpec.QueueConn: where the pool's queue lives, as host data

The queue's address was a literal in a script that ships in the repository (`pool/loop` exported one operator's host, port, database and role). It is the operator's DATA: the host profile (`$LUNG_HOST_PROFILE`, `~/.lung/host.json`)
carries `"queue": {"host": "...", "port": N, "db": "..."}`, and `LUNG_POOL_HOST`, `LUNG_POOL_PORT`, `LUNG_POOL_DB` and `LUNG_POOL_USER` in the environment take precedence when set (an empty value is unset). The role is
`h_<id>` from the profile's `id` unless `LUNG_POOL_USER` says otherwise. This builds the address from those two sources as a pure function and REFUSES, naming the key, when the host, the port or the database is in neither: there is no default
address, port or database name anywhere. The password is not here: the secret store is the operator's and stays a port (docs/pool-hosts.md). `Lung.PoolQueue.connFromProfile` reads the environment and the file and starts nothing else.

Proved, each beside a non-vacuity witness: `hostOf_env`, `portOf_env`, `dbOf_env`, `userOf_env` (the environment wins over any profile), `addrOf_env_wins` (all four set: the profile is never consulted), `hostOf_profile` and `portOf_profile`
(the profile alone is enough), `hostOf_refuses` and `portOf_refuses` and `dbOf_refuses` (in neither: a typed refusal naming the key), `portOf_env_not_number` (an environment port that is not a number is refused, not replaced by the profile's),
`userOf_default` (`h_<id>`), `clientEnv_address` and `clientEnv_refuses` (the client's environment carries the address, or the refusal's text), `profilePathOf_env` and `profilePathOf_default`, `userOf_refuses_no_id`, `addrOf_profile_alone` (a whole profile gives a whole address). -/
namespace LungSpec.QueueConn
open Lean

/-- The four environment variables, as read (`none`: unset). -/
structure Env where
  host : Option String := none
  port : Option String := none
  db : Option String := none
  user : Option String := none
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
  deriving DecidableEq, Repr

def Refusal.text : Refusal → String
  | .missing k => s!"the pool queue has no `{k}`: set it in the host profile or the environment"
  | .wrongType k => s!"the host profile's `{k}` is not of its type"
  | .notNumber k => s!"{k} is not a number"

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

/-- The role: the environment's, else `h_<id>` from the profile's `id`, else a refusal. -/
def userOf (prof : Json) (e : Env) : Except Refusal String :=
  match nonEmpty e.user with
  | some u => .ok u
  | none =>
    match prof.getObjVal? "id" with
    | .ok v =>
      match v.getStr? with
      | .ok id => if id = "" then .error (.missing "id") else .ok s!"h_{id}"
      | .error _ => .error (.wrongType "id")
    | .error _ => .error (.missing "id")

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

/-- **The client's environment** for a host profile and the four variables: `LC_ALL`, the address (`PGHOST`, `PGPORT`, `PGDATABASE`, `PGUSER`), the connect timeout (default 5 s: a hung connect is the harm it prevents, docs/limits.md) and the password file
(`$home/pool.pgpass` unless named; unset when `PGPASSWORD` is set), or the address's refusal as text. -/
def clientEnv (prof : Json) (hostE portE dbE userE : Option String) (r : Rest) : Except String (List (String × Option String)) :=
  match addrOf prof { host := hostE, port := portE, db := dbE, user := userE } with
  | .error why => .error why.text
  | .ok a => .ok [("LC_ALL", some "C"), ("PGHOST", some a.host), ("PGPORT", some (toString a.port)), ("PGDATABASE", some a.db), ("PGUSER", some a.user),
      ("PGCONNECT_TIMEOUT", some ((nonEmpty r.timeout).getD "5")), ("PGPASSFILE", if r.hasPassword then none else some ((nonEmpty r.passfile).getD s!"{r.home}/pool.pgpass"))]

/-! ## The environment wins -/

theorem hostOf_env (prof : Json) (e : Env) (h : String) (hh : nonEmpty e.host = some h) : hostOf prof e = .ok h := by
  simp [hostOf, hh]

theorem portOf_env (prof : Json) (e : Env) (s : String) (n : Nat) (hs : nonEmpty e.port = some s) (hn : ServeRun.natOfText s = some n) : portOf prof e = .ok n := by
  simp [portOf, hs, hn]

theorem dbOf_env (prof : Json) (e : Env) (d : String) (hd : nonEmpty e.db = some d) : dbOf prof e = .ok d := by
  simp [dbOf, hd]

theorem userOf_env (prof : Json) (e : Env) (u : String) (hu : nonEmpty e.user = some u) : userOf prof e = .ok u := by
  simp [userOf, hu]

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
theorem userOf_default (prof : Json) (e : Env) (id : String) (hu : nonEmpty e.user = none) (hid : prof.getObjVal? "id" = .ok (Json.str id)) (hne : id ≠ "") :
    userOf prof e = .ok s!"h_{id}" := by
  simp [userOf, hu, hid, Json.getStr?, hne, pure, Except.pure]

theorem userOf_refuses_no_id (prof : Json) (e : Env) (hu : nonEmpty e.user = none) (hid : ∃ m, prof.getObjVal? "id" = .error m) : userOf prof e = .error (.missing "id") := by
  obtain ⟨m, hm⟩ := hid
  simp [userOf, hu, hm]

theorem clientEnv_address (t : Json) (h p d u : Option String) (r : Rest) (a : Addr) (hh : addrOf t { host := h, port := p, db := d, user := u } = .ok a) :
    ∃ e, clientEnv t h p d u r = .ok e ∧ e.lookup "PGHOST" = some (some a.host) ∧ e.lookup "PGPORT" = some (some (toString a.port)) ∧ e.lookup "PGDATABASE" = some (some a.db) ∧ e.lookup "PGUSER" = some (some a.user) := by
  simp [clientEnv, hh, List.lookup]

theorem clientEnv_refuses (t : Json) (h p d u : Option String) (r : Rest) (why : Refusal) (hh : addrOf t { host := h, port := p, db := d, user := u } = .error why) :
    clientEnv t h p d u r = .error why.text := by
  simp [clientEnv, hh]

def qProfile : Json := Json.mkObj [("id", "h1"), ("queue", Json.mkObj [("host", "q"), ("port", 1), ("db", "d")])]

/-- A password in the environment unsets the password file; without one the default is `<home>/pool.pgpass`. -/
example : clientEnv qProfile none none none none ⟨none, false, none, "/h"⟩
    = .ok [("LC_ALL", some "C"), ("PGHOST", some "q"), ("PGPORT", some "1"), ("PGDATABASE", some "d"), ("PGUSER", some "h_h1"), ("PGCONNECT_TIMEOUT", some "5"), ("PGPASSFILE", some "/h/pool.pgpass")] := rfl

example : clientEnv qProfile (some "e") (some "2") none none ⟨some "9", true, none, "/h"⟩
    = .ok [("LC_ALL", some "C"), ("PGHOST", some "e"), ("PGPORT", some "2"), ("PGDATABASE", some "d"), ("PGUSER", some "h_h1"), ("PGCONNECT_TIMEOUT", some "9"), ("PGPASSFILE", none)] := rfl

example : clientEnv (Json.mkObj []) none none none none ⟨none, false, none, "/h"⟩ = .error "the pool queue has no `queue.host`: set it in the host profile or the environment" := rfl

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

/-- A whole profile alone gives a whole address. -/
theorem addrOf_profile_alone : ∃ a, addrOf witnessProfile {} = .ok a ∧ a.host = "queue.example" ∧ a.port = 6000 ∧ a.db = "qdb" ∧ a.user = "h_h1" :=
  ⟨⟨"queue.example", 6000, "qdb", "h_h1"⟩, rfl, rfl, rfl, rfl, rfl⟩

end LungSpec.QueueConn
