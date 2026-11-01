import Lung.Runtime
import Lung.JournalIO
import Lung.Durable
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
    | .cancel => (b, [])

/-- 0 principal, 1 chief, 2 steward, 3 crew (all under the steward). -/
def topo : Topology where
  role a := match a with
    | 0 => some .principal | 1 => some .chief | 2 => some .steward | 3 => some .crew | 4 => some .crew | _ => none
  parent a := match a with
    | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 2 | _ => none

/-- Rough token estimate (bytes / 3, deliberately high; rung's rule). Fixed at admission. -/
def estimateTokens (text : String) : Nat := (text.utf8ByteSize + 2) / 3

/-- The request body for a context: each block is a message, in order, byte for byte. -/
def chatBody (model : String) (msgs : Array (String × String)) : String :=
  (Json.mkObj [("model", model),
    ("messages", Json.arr (msgs.map fun (role, text) =>
      Json.mkObj [("role", role), ("content", text)])),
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

/-- Provider-reported prompt tokens and cached prompt tokens, when present (cache coherence, M2). -/
def parseCache (resp : String) : Option (Nat × Nat) := do
  let j ← (Json.parse resp).toOption
  let u ← (j.getObjVal? "usage").toOption
  let pt ← (u.getObjVal? "prompt_tokens").toOption >>= fun t => t.getNat?.toOption
  let ct := ((u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  pure (pt, ct)

def cap : Nat := 8
def nActors : Nat := 5

def initRt : Lung.Rt Beh :=
  { st := #[.sink none, .sink none, .sink none, .agent (Agent.init 20000 2000 4000), .sink none],
    mail := Array.replicate nActors [], sys := Array.replicate nActors [],
    llm := Array.replicate nActors none, cancel := Array.replicate nActors false }

def report (rt : Lung.Rt Beh) (store : Array String) : IO UInt32 :=
  match rt.st[2]! with
  | .sink (some (.ref rid _)) => do IO.println s!"report from agent: {store[rid]!}"; return 0
  | .sink (some (.failure k)) => do IO.eprintln s!"agent reported failure: {repr k}"; return 2
  | _ => do IO.eprintln "no report received"; return 1

/-- Rebuild the world from a journal alone (crash recovery). -/
def recover (path : String) : IO UInt32 := do
  let loaded ← Lung.loadJournal path
  if loaded.tornBytes > 0 then
    IO.eprintln s!"[recover] ignoring a torn tail of {loaded.tornBytes} bytes"
  let entries := loaded.entries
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

/-- Rebuild store and runtime from a journal's entries. -/
def rebuild (entries : Array Lung.Entry) : IO (Array String × Lung.Rt Beh) := do
  let mut store : Array String := #[]
  let mut rt := initRt
  for e in entries do
    match e with
    | .put h t =>
      if h != store.size then throw (IO.userError s!"journal: put {h} out of order")
      store := store.push t
    | .act x =>
      if x.actor ≥ nActors then throw (IO.userError "journal: actor out of range")
      rt := Lung.applyAction step topo cap rt x
  return (store, rt)

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--replay" then
    return ← recover (args.getD 1 "lung.journal")
  let recovering := args.head? == some "--recover"
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let model := (← IO.getEnv "LUNG_MODEL").getD "openai/gpt-4o-mini"
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  let timeoutMs : UInt32 := ((← IO.getEnv "LUNG_TIMEOUT_MS").bind String.toNat?).getD 120000 |>.toUInt32
  let jenv := (← IO.getEnv "LUNG_JOURNAL").getD "lung.journal"
  let jpath := if recovering then args.getD 1 "lung.journal" else jenv
  let crash := (← IO.getEnv "LUNG_CRASH").isSome
  let chain ← IO.mkRef Lung.genesis
  let recovered ← if recovering then
      do
        let loaded ← Lung.loadJournal jpath
        if loaded.tornBytes > 0 then
          IO.eprintln s!"[recover] dropping a torn tail of {loaded.tornBytes} bytes"
          Lung.journalTruncate jpath loaded.goodBytes.toUInt64
        chain.set loaded.chain
        let (st, r) ← rebuild loaded.entries
        pure (some (st, r))
    else do IO.FS.writeFile jpath ""; pure none
  let store ← IO.mkRef ((recovered.map (·.1)).getD #[])
  -- write-ahead: record, then apply
  let log (e : Lung.Entry) : IO Unit := Lung.appendEntry jpath chain e
  let put (s : String) : IO Payload := do
    let h ← store.modifyGet fun a => (a.size, a.push s)
    log (.put h s); pure (.ref h (estimateTokens s))
  let mut rt := (recovered.map (·.2)).getD initRt
  let exec (x : Action) (rt : Lung.Rt Beh) : IO (Lung.Rt Beh) := do
    if let .inject a e := x then
      if let some why := LungSpec.injectOutcome topo cap (rt.abs default) a e then
        IO.eprintln s!"[inject] refused ({repr why}); nothing was queued"
    log (.act x); pure (Lung.applyAction step topo cap rt x)
  -- commission: steward (2) -> agent (3)
  let steer := (← IO.getEnv "LUNG_STEER")
  let mut steerPending := steer.isSome
  let mut cancelled := false
  let followUp := (← IO.getEnv "LUNG_FOLLOWUP")   -- sent by sibling 4: a follow-up, not a steer
  let mut prevCtx : List Block := []
  if recovering then
    -- settle every call the crash left in flight (journaled, so recovery is replayable)
    let acts := LungSpec.settleActions nActors (rt.abs default)
    IO.eprintln s!"[recover] {acts.length} in-flight call(s) settled as interrupted"
    for x in acts do rt ← exec x rt
  else
    rt ← exec (.inject 3 ⟨2, ← put prompt⟩) rt
  for _ in [0:1000] do
    -- scheduling policy (Schedule.lean): never block with ready work. Run ready actors until the
    -- world is quiescent, then (and only then) wait on the outside world for one call.
    let mut ready := true
    while ready do
      match LungSpec.readyActor nActors (rt.abs default) with
      | some a => rt ← exec (.run a) rt
      | none => ready := false
    let inflight := (List.range nActors).find? fun a => (rt.llm.getD a none).isSome
    if inflight.isNone then break
    for a in inflight.toList do
      match rt.llm.getD a none with
      | none => pure ()
      | some req =>
        if crash then
          IO.eprintln "[crash] simulated process death with a call in flight"
          IO.Process.exit 9
        -- cache coherence (decision 0002): each request must extend the previous one
        let st ← store.get
        let extends_ := prevCtx.isPrefixOf req.context
        IO.eprintln s!"[agent {a}] request: {req.context.length} blocks, ~{(req.context.map Block.size).foldl (· + ·) 0} tokens, extends previous: {extends_}{if req.final then " [final]" else ""}"
        prevCtx := req.context
        -- a message arriving mid-run is buffered, never lost
        if steerPending then
          steerPending := false
          rt ← exec (.inject a ⟨2, ← put (steer.getD "")⟩) rt
          rt ← exec (.run a) rt   -- the agent takes the message into its pending buffer while the call is out
        if let some fu := followUp then
          if prevCtx.length ≤ 1 then
            rt ← exec (.inject a ⟨4, ← put fu⟩) rt
            rt ← exec (.run a) rt
        -- cancellation demo: a cancel arrives while the call is out
        let cancelMode := (← IO.getEnv "LUNG_CANCEL")
        if cancelMode.isSome && !cancelled then
          cancelled := true
          IO.eprintln s!"[agent {a}] cancel requested ({cancelMode.getD ""})"
          rt ← exec (.cancel a) rt
          rt ← exec (.run a) rt
          if cancelMode == some "abort" then
            IO.eprintln s!"[agent {a}] call aborted by the runtime; settled as interrupted"
            rt ← exec (.complete a (.failed ⟨.interrupted, none⟩)) rt
            continue
        let msgs : Array (String × String) := req.context.toArray.map fun
          | .user _ (.ref h _) => ("user", st[h]!)
          | .user _ (.failure k) => ("user", s!"[{repr k}]")
          | .assistant (.ref h _) => ("assistant", st[h]!)
          | .assistant (.failure k) => ("assistant", s!"[{repr k}]")
        -- the spec's bounded delay; the runtime adds up to ±20% jitter, never above the cap
        if req.delayMs > 0 then
          let j ← IO.rand 80 120
          let ms := min (req.delayMs * j / 100) (max req.delayMs 120000)
          IO.eprintln s!"[agent {a}] retrying after {ms} ms"
          IO.sleep ms.toUInt32
        IO.eprintln s!"[agent {a}] LLM call -> {model}"
        let res ← (Lung.httpPost (base ++ "/chat/completions") key (chatBody model msgs) timeoutMs).toBaseIO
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
            | .ok (text, cost) => do
              if let some (pt, ct) := parseCache body then
                IO.eprintln s!"[agent {a}] usage: prompt {pt} tokens, cached {ct}"
              pure (.reply (← put text) cost)
        unless LungSpec.quiescentB nActors (rt.abs default) do
          throw (IO.userError "scheduling violation: blocking completion with ready work")
        rt ← exec (.complete a r) rt
  report rt (← store.get)
