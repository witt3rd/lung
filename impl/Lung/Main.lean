import Lung.Runtime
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

def parseReply (resp : String) : Except String String := do
  let j ← Json.parse resp
  let c ← j.getObjVal? "choices"
  let m ← (← c.getArrVal? 0).getObjVal? "message"
  (← m.getObjVal? "content").getStr?

def main (args : List String) : IO UInt32 := do
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let model := (← IO.getEnv "LUNG_MODEL").getD "openai/gpt-4o-mini"
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  let cap := 8
  let store ← IO.mkRef (#[] : Array String)
  let put (s : String) : IO Nat := store.modifyGet fun a => (a.size, a.push s)
  let promptId ← put prompt
  let mk (b : Beh) := b
  let n := 4
  let mut rt : Lung.Rt Beh :=
    { st := #[mk (.sink none), mk (.sink none), mk (.sink none), mk (.agent (Agent.init 3))],
      mail := (Array.replicate n []).set! 3 [⟨2, .ref promptId⟩],   -- commission: steward -> agent
      sys := Array.replicate n [], llm := Array.replicate n none }
  -- run to quiescence
  for _ in [0:100] do
    for a in [0:n] do
      rt := Lung.runOne step topo cap rt a
      match rt.llm.getD a none with
      | none => pure ()
      | some (.status _) => pure ()
      | some (.ref pid) =>
        let p := (← store.get)[pid]!
        IO.eprintln s!"[agent {a}] LLM call ({p.length} chars) -> {model}"
        let res ← (Lung.httpPost (base ++ "/chat/completions") key (chatBody model p)).toBaseIO
        let r : Option Payload ← match res with
          | .error e => IO.eprintln s!"[agent {a}] transport error: {e}"; pure none
          | .ok body =>
            match parseReply body with
            | .error e => IO.eprintln s!"[agent {a}] bad reply: {e}"; pure none
            | .ok text => do let h ← put text; pure (some (Payload.ref h))
        rt := Lung.llmComplete cap rt a r
  match rt.st[2]! with
  | .sink (some (.ref rid)) =>
    IO.println s!"report from agent: {(← store.get)[rid]!}"
    return 0
  | .sink (some (.status c)) =>
    IO.eprintln s!"agent reported failure: {repr c}"
    return 2
  | _ =>
    IO.eprintln "no report received"
    return 1
