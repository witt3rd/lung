import Lean.Data.Json
/-! # The pool's queue port: the store's verbs over `psql`

The port of the leased work queue (`VbmDispatcher.Pool`'s store laws: send once, claim with one winner, renew and finish fenced by the delivery number, snapshot, outcomes), implemented as a client of Postgres with the `lung` functions of
`pool/sql/lung.sql`. A BOUNDARY: it starts `psql` with the query on stdin and the values as `-v` variables (never spliced into the SQL text), and it decides nothing. Every answer is typed. The database being unreachable is `psql`'s EXIT CODE 2
(it could not connect), a query the database refused is exit code 3 (`ON_ERROR_STOP`), and nothing reads psql's words to tell them apart (the shell implementation, `pool/lung-q`, matched its error text for this).
The store's laws are `pool/conformance.sh`'s: `LUNG_Q=.lake/build/bin/lung-queue pool/conformance.sh` runs them against this implementation through the verbs of `Lung.PoolQueue.cli`. -/
namespace Lung.PoolQueue
open Lean

/-- How to reach the database: the client command (default `psql`, or any command that reads SQL on stdin) and the environment it runs with. -/
structure Conn where
  psql : Array String := #["psql"]
  env : Array (String × Option String) := #[]

/-- Why a verb gave no answer. -/
inductive Err where
  /-- The database could not be reached (psql's exit code 2): fail-stop, nothing started, never a local spool. -/
  | unreachable (words : String)
  /-- The database refused the query, or the client failed some other way (exit codes 3 and the rest), or the answer was not one the verb can have. -/
  | refused (words : String)
  deriving Repr

private def trimmed (s : String) : String := s.trimAscii.toString

/-- Run a query: the text on stdin, the values as psql variables. The answer is psql's stdout (one value per line, `-qtA`), typed by the exit code alone. -/
def run (c : Conn) (query : String) (vars : List (String × String)) : IO (Except Err String) := do
  let (cmd, pre) := match c.psql.toList with
    | x :: rest => (x, rest.toArray)
    | [] => ("psql", #[])
  let args := pre ++ #["-X", "-qtA", "-v", "ON_ERROR_STOP=1"] ++ vars.foldl (fun a (k, v) => a ++ #["-v", s!"{k}={v}"]) #[]
  let child ← IO.Process.spawn { cmd, args, env := c.env, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr (query ++ "\n")
  stdin.flush
  let out ← child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let code ← child.wait
  match code with
  | 0 => pure (.ok (trimmed out))
  | 2 => pure (.error (.unreachable (trimmed err)))
  | _ => pure (.error (.refused (trimmed err)))

private def asNat (what s : String) : Except Err Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error (.refused s!"{what}: the database answered {s}, not a number")

/-- `lung.send`: the message id, or none when this id was sent before (an id is sent once, ever). -/
def send (c : Conn) (q id : String) (body : String := "{}") (delay : Nat := 0) : IO (Except Err (Option Nat)) := do
  match ← run c "select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)" [("q", q), ("id", id), ("body", body), ("delay", toString delay)] with
  | .error e => pure (.error e)
  | .ok "" => pure (.ok none)
  | .ok r => pure ((asNat "send" r).map some)

/-- What a claim hands the claimant: the message, its delivery number (the fencing token of every renewal and of the finish) and the item's body. -/
structure Claimed where
  msg : Nat
  gen : Nat
  body : Json

/-- `lung.claim`: the item by id (`none`: the head of the queue, an inbox). `none` when nothing can be claimed (leased, delayed, absent, exhausted). -/
def claim (c : Conn) (q : String) (id : Option String) (lease : Nat) : IO (Except Err (Option Claimed)) := do
  let sql := "select json_build_object('msg_id', msg_id, 'gen', gen, 'body', body) from lung.claim(:'q', nullif(:'id', ''), :'lease'::int)"
  match ← run c sql [("q", q), ("id", id.getD ""), ("lease", toString lease)] with
  | .error e => pure (.error e)
  | .ok "" => pure (.ok none)
  | .ok r =>
    match Json.parse r with
    | .error e => pure (.error (.refused s!"claim: the answer is not JSON: {e}"))
    | .ok j =>
      match j.getObjVal? "msg_id" >>= (·.getNat?), j.getObjVal? "gen" >>= (·.getNat?), j.getObjVal? "body" with
      | .ok m, .ok g, .ok b => pure (.ok (some ⟨m, g, b⟩))
      | _, _, _ => pure (.error (.refused "claim: the answer lacks msg_id, gen or body"))

/-- A query that answers one boolean: `t` true, `f` (or nothing) false, anything else is not an answer. -/
private def yes (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err Bool) := do
  match ← run c sql vars with
  | .error e => pure (.error e)
  | .ok "t" => pure (.ok true)
  | .ok "f" | .ok "" => pure (.ok false)
  | .ok r => pure (.error (.refused s!"unexpected answer: {r}"))

/-- `lung.renew`: renewed (true), or refused (false: a stale delivery number, or not the holder). -/
def renew (c : Conn) (q : String) (msg gen lease : Nat) : IO (Except Err Bool) :=
  yes c "select lung.renew(:'q', :'m'::bigint, :'g'::int, :'l'::int)" [("q", q), ("m", toString msg), ("g", toString gen), ("l", toString lease)]

/-- `lung.finish`: recorded (true; a retry after a lost reply is true again), or refused (false). -/
def finish (c : Conn) (q : String) (msg gen : Nat) (outcome : String) : IO (Except Err Bool) :=
  yes c "select lung.finish(:'q', :'m'::bigint, :'g'::int, :'o'::jsonb)" [("q", q), ("m", toString msg), ("g", toString gen), ("o", outcome)]

private def lines (s : String) : List String := (s.splitOn "\n").filter (· ≠ "")

/-- Every live message, one JSON row each: what `choose` reads. -/
def snapshot (c : Conn) (q : String) : IO (Except Err (List String)) := do
  let sql := "select json_build_object('msg_id', msg_id, 'gen', gen, 'visible', visible, 'exhausted', exhausted, 'host', host, 'enq_at', enq_at, 'vt_at', vt_at, 'db_now', db_now, 'body', body) from lung.snapshot(:'q')"
  pure ((← run c sql [("q", q)]).map lines)

/-- Every finished message, one JSON row each. -/
def outcomes (c : Conn) (q : String) : IO (Except Err (List String)) := do
  let sql := "select json_build_object('msg_id', msg_id, 'id', id, 'gen', gen, 'host', host, 'at', at, 'body', body) from lung.outcomes(:'q')"
  pure ((← run c sql [("q", q)]).map lines)

def cancel (c : Conn) (q id : String) : IO (Except Err Bool) := yes c "select lung.cancel(:'q', :'id')" [("q", q), ("id", id)]
def release (c : Conn) (q : String) (msg : Nat) : IO (Except Err Bool) := yes c "select lung.release(:'q', :'m'::bigint)" [("q", q), ("m", toString msg)]
def closeQueue (c : Conn) (q : String) : IO (Except Err Bool) := yes c "select lung.close_queue(:'q')" [("q", q)]
def openQueue (c : Conn) (q : String) : IO (Except Err Unit) := do pure ((← run c "select lung.open_queue(:'q')" [("q", q)]).map fun _ => ())
def ping (c : Conn) : IO (Except Err String) := run c "select 'ok ' || session_user" []

/-! ## The command line: the verbs and exit codes of `pool/lung-q` -/

/-- The connection from the environment, as `pool/lung-q` reads it: `LUNG_POOL_HOST` (or `PGHOST`), `LUNG_POOL_PORT`, `LUNG_POOL_DB`, `LUNG_POOL_USER` (default `h_<this host>`), the connect timeout, and the password from
`PGPASSWORD` or from `PGPASSFILE` (default `$LUNG_HOME/pool.pgpass`); `LUNG_POOL_PSQL` names another client command. A missing host is none: there is nowhere to ask. -/
def connFromEnv : IO (Option Conn) := do
  let get (k : String) : IO (Option String) := do pure ((← IO.getEnv k).filter (· ≠ ""))
  let home := (← get "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let host := (← get "LUNG_POOL_HOST") <|> (← get "PGHOST")
  let psql := match ← get "LUNG_POOL_PSQL" with
    | some s => (s.splitOn " ").filter (· ≠ "") |>.toArray
    | none => #["psql"]
  if host.isNone && (← get "LUNG_POOL_PSQL").isNone then return none
  let hostname := (← (try IO.FS.readFile "/etc/hostname" catch _ => pure "")).trimAscii.toString
  let short := (hostname.splitOn ".").headD hostname
  let user := (← get "LUNG_POOL_USER") <|> (← get "PGUSER") |>.getD s!"h_{short}"
  let pw := (← get "PGPASSWORD")
  let passfile := (← get "PGPASSFILE").getD s!"{home}/pool.pgpass"
  pure (some { psql, env := #[("LC_ALL", some "C"), ("PGHOST", host), ("PGPORT", some ((← get "LUNG_POOL_PORT") <|> (← get "PGPORT") |>.getD "5432")),
    ("PGDATABASE", some ((← get "LUNG_POOL_DB") <|> (← get "PGDATABASE") |>.getD "lungpool")), ("PGUSER", some user),
    ("PGCONNECT_TIMEOUT", some ((← get "PGCONNECT_TIMEOUT").getD "5")),
    ("PGPASSFILE", if pw.isSome then none else some passfile)] })

def usage : String := "usage: lung-queue send QUEUE ID [BODY_JSON] [DELAY_S] | claim QUEUE ID|- LEASE_S | renew QUEUE MSG GEN LEASE_S | finish QUEUE MSG GEN OUTCOME_JSON | snapshot QUEUE | outcomes QUEUE | cancel QUEUE ID | release QUEUE MSG | open QUEUE | close QUEUE | ping"

/-- Exit codes: 0 answered, 10 a typed no (sent before, nothing to claim, a refused renewal or finish), 3 the database is unreachable, 2 a usage error or a query the database refused. -/
def report {α : Type} (r : Except Err α) (ok : α → IO UInt32) : IO UInt32 :=
  match r with
  | .ok a => ok a
  | .error (.unreachable w) => do IO.eprintln s!"lung-queue: queue unreachable: {w}"; pure 3
  | .error (.refused w) => do IO.eprintln s!"lung-queue: {w}"; pure 2

def yesNo (r : Except Err Bool) : IO UInt32 := report r fun b => pure (if b then 0 else 10)

def cli (c : Conn) (args : List String) : IO UInt32 := do
  let usageErr : IO UInt32 := do IO.eprintln usage; pure 2
  let nat (s : String) (k : Nat → IO UInt32) : IO UInt32 := match s.toNat? with | some n => k n | none => do IO.eprintln s!"lung-queue: {s} is not a number"; pure 2
  match args with
  | "send" :: q :: id :: rest =>
    let (body, delay) := match rest with | [] => ("{}", "0") | [b] => (b, "0") | b :: d :: _ => (b, d)
    nat delay fun d => do report (← send c q id body d) fun | some m => do IO.println m; pure 0 | none => pure 10
  | ["claim", q, id, lease] =>
    nat lease fun l => do report (← claim c q (if id == "-" then none else some id) l) fun
      | some cl => do IO.println (Json.mkObj [("msg_id", toJson cl.msg), ("gen", toJson cl.gen), ("body", cl.body)]).compress; pure 0
      | none => pure 10
  | ["renew", q, m, g, l] => nat m fun m => nat g fun g => nat l fun l => do yesNo (← renew c q m g l)
  | ["finish", q, m, g, o] => nat m fun m => nat g fun g => do yesNo (← finish c q m g o)
  | ["snapshot", q] => do report (← snapshot c q) fun ls => do ls.forM IO.println; pure 0
  | ["outcomes", q] => do report (← outcomes c q) fun ls => do ls.forM IO.println; pure 0
  | ["cancel", q, id] => do yesNo (← cancel c q id)
  | ["release", q, m] => nat m fun m => do yesNo (← release c q m)
  | ["open", q] => do report (← openQueue c q) fun _ => pure 0
  | ["close", q] => do yesNo (← closeQueue c q)
  | ["ping"] => do report (← ping c) fun s => do IO.println s; pure 0
  | _ => usageErr

def main (args : List String) : IO UInt32 := do
  match ← connFromEnv with
  | none => IO.eprintln "lung-queue: no database host: set LUNG_POOL_HOST (the one config value that says where the pool lives)"; pure 2
  | some c => cli c args

end Lung.PoolQueue
