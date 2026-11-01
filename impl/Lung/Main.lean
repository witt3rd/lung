import Lung.Runtime
import Lung.JournalIO
import Lung.Http
import Lean.Data.Json
/-! `lung-agent "prompt"`: the first real LLM call through the verified loop.

Topology: 0 principal, 1 chief, 2 steward (stub sink), 3 crew = the agent. The steward commissions
the agent with the prompt; the agent calls the model and reports the reply back to the steward.
Payloads are handles into an out-of-line store (the spec's `Payload := Nat`). -/
open LungSpec Lean

/-- Actor behaviours in this demo: the verified agent, or a sink that records its last report. -/
inductive Beh where
  | agent (a : Agent)
  | sink (got : Option Payload)
  deriving Inhabited

def step (b : Beh) (ev : Event) : Beh × List Effect :=
  match b with
  | .agent a => let r := agentStep (fun _ => false) a ev; (.agent r.1, r.2)
  | .sink _ =>
    match ev with
    | .deliver e => (.sink (some e.payload), [])
    | .sys _ => (b, [])

/-- 0 principal, 1 chief, 2 steward, 3 crew (all under the steward). -/
def topo : Topology where
  role a := match a with
    | 0 => some .principal | 1 => some .chief | 2 => some .steward | 3 => some .crew | _ => none
  parent a := match a with
    | 1 => some 0 | 2 => some 1 | 3 => some 2 | _ => none

def chatBody (model prompt : String) : String :=
  (Json.mkObj [("model", model),
    ("messages", Json.arr #[Json.mkObj [("role", "user"), ("content", prompt)]]),
    ("max_tokens", (1024 : Nat))]).compress

/-- The reply text and the call's cost in tokens (`usage.total_tokens`; 0 if absent, which the
spec still charges as one unit). -/
def parseReply (resp : String) : Except String (String × Nat) := do
  let j ← Json.parse resp
  let c ← j.getObjVal? "choices"
  let m ← (← c.getArrVal? 0).getObjVal? "message"
  let text ← (← m.getObjVal? "content").getStr?
  let cost := ((j.getObjVal? "usage").toOption.bind fun u => (u.getObjVal? "total_tokens").toOption.bind
    fun t => t.getNat?.toOption).getD 0
  pure (text, cost)

def cap : Nat := 8
def nActors : Nat := 4

def initRt : Lung.Rt Beh :=
  { st := #[.sink none, .sink none, .sink none, .agent (Agent.init 20000 2000)],
    mail := Array.replicate nActors [], sys := Array.replicate nActors [],
    llm := Array.replicate nActors none }

def report (rt : Lung.Rt Beh) (store : Array String) : IO UInt32 :=
  match rt.st[2]! with
  | .sink (some (.ref rid)) => do IO.println s!"report from agent: {store[rid]!}"; return 0
  | .sink (some (.failure k)) => do IO.eprintln s!"agent reported failure: {repr k}"; return 2
  | _ => do IO.eprintln "no report received"; return 1

/-- Rebuild the world from a journal alone (crash recovery). -/
def recover (path : String) : IO UInt32 := do
  let entries ← Lung.readJournal path
  let mut store : Array String := #[]
  let mut rt := initRt
  let mut n := 0
  for e in entries do
    match e with
    | .put h t =>
      if h != store.size then throw (IO.userError s!"journal: put {h} out of order")
      store := store.push t
    | .act x =>
      if x.actor ≥ nActors then throw (IO.userError "journal: actor out of range")
      rt := Lung.applyAction step topo cap rt x
      n := n + 1
  IO.eprintln s!"[recover] replayed {n} actions from {path}"
  report rt store

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--replay" then
    return ← recover (args.getD 1 "lung.journal")
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let model := (← IO.getEnv "LUNG_MODEL").getD "openai/gpt-4o-mini"
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  let timeoutMs : UInt32 := ((← IO.getEnv "LUNG_TIMEOUT_MS").bind String.toNat?).getD 120000 |>.toUInt32
  let jpath := (← IO.getEnv "LUNG_JOURNAL").getD "lung.journal"
  IO.FS.writeFile jpath ""
  let jh ← IO.FS.Handle.mk jpath .append
  let store ← IO.mkRef (#[] : Array String)
  -- write-ahead: record, then apply
  let log (e : Lung.Entry) : IO Unit := do
    jh.putStrLn e.toJson.compress; jh.flush
  let put (s : String) : IO Nat := do
    let h ← store.modifyGet fun a => (a.size, a.push s)
    log (.put h s); pure h
  let mut rt := initRt
  let exec (x : Action) (rt : Lung.Rt Beh) : IO (Lung.Rt Beh) := do
    log (.act x); pure (Lung.applyAction step topo cap rt x)
  -- commission: steward (2) -> agent (3)
  let promptId ← put prompt
  rt ← exec (.inject 3 ⟨2, .ref promptId⟩) rt
  for _ in [0:100] do
    for a in [0:nActors] do
      -- only schedule an actor that has work (no-op runs are not journaled)
      if (rt.sys.getD a []).isEmpty && (rt.mail.getD a []).isEmpty then continue
      rt ← exec (.run a) rt
      match rt.llm.getD a none with
      | none => pure ()
      | some req =>
        match req.prompt with
        | .failure _ => pure ()
        | .ref pid =>
          let p := (← store.get)[pid]!
          -- the spec's bounded delay; the runtime adds up to ±20% jitter, never above the cap
          if req.delayMs > 0 then
            let j ← IO.rand 80 120
            let ms := min (req.delayMs * j / 100) (max req.delayMs 120000)
            IO.eprintln s!"[agent {a}] retrying after {ms} ms"
            IO.sleep ms.toUInt32
          IO.eprintln s!"[agent {a}] LLM call ({p.length} chars){if req.final then " [final]" else ""} -> {model}"
          let res ← (Lung.httpPost (base ++ "/chat/completions") key (chatBody model p) timeoutMs).toBaseIO
          let r : Completion ← match res with
            | .error e =>
              let (f, msg) := Lung.classifyError (toString e)
              IO.eprintln s!"[agent {a}] provider failure ({repr f.cls}): {msg}"
              pure (.failed f)
            | .ok body =>
              match parseReply body with
              | .error e =>
                IO.eprintln s!"[agent {a}] bad reply: {e}"
                pure (.failed ⟨.output, none⟩)
              | .ok (text, cost) => do let h ← put text; pure (.reply (.ref h) cost)
          rt ← exec (.complete a r) rt
  report rt (← store.get)
