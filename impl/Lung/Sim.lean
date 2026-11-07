import Lung.Runtime
import Lung.JournalIO
import Lung.Durable
import Lung.Admission
import LungSpec.Policy
import Lung.Breaker
import Lung.Limits
import Lung.Models
import Lung.Inbox
import Lung.Copilot
import Lung.Python
import Lung.Instructions
import Lung.Native
import Lung.Llm
import Lung.Fleet
import Lung.Ledger
import Lung.Chief

import Lung.Http
import Lung.ClassifyTest
import Lean.Data.Json
/-! `lung-sim`: scale and fleet simulations of the verified actor runtime (decision 0007: the agent itself is `lung-agent`, the interpreter over the proved machine).

The first real LLM call through the old verified loop:

Topology: 0 principal, 1 chief, 2 steward (stub sink), 3 crew = the agent. The steward commissions
the agent with the prompt; the agent calls the model and reports the reply back to the steward.
Payloads are handles into an out-of-line store (the spec's `Payload := Nat`). -/
open LungSpec Lean Lung.Llm

/-- Actor behaviours in this demo: the verified agent, or a sink that records its last report. -/
inductive Beh where
  | agent (a : Agent)
  | sink (got : Option Payload)
  deriving Inhabited

def step (b : Beh) (ev : Event) : Beh × List Effect :=
  match b with
  | .agent a => let r := agentStepH (fun _ => false) a ev; (.agent r.1, r.2)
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
def cap : Nat := 8

/-- Supervisor restart (`Agent.restart`): replace the failed child by a fresh agent with the budget it had
left, and clear the steward's last report. Journaled as `Entry.restart`, so replay reproduces it. -/
def applyRestart (rt : Lung.Rt Beh) (a : Nat) : Lung.Rt Beh :=
  match rt.st[a]? with
  | some (.agent old) => { rt with st := (rt.st.set! a (.agent (Agent.restart old))).set! 2 (.sink none) }
  | _ => rt

def nActors : Nat := 5

def initRt (lim : Lung.Limits) (bySum : Bool) : Lung.Rt Beh :=
  { st := #[.sink none, .sink none, .sink none, .agent (Agent.init lim.budget lim.reserve lim.admitCap lim.ctxLimit lim.followCap true bySum), .sink none],
    mail := Array.replicate nActors [], sys := Array.replicate nActors [],
    llm := Array.replicate nActors none, cancel := Array.replicate nActors false }

/-- The tool-call syntax the model is taught: a reply whose first line is `TOOL read_file PATH PAGE` or
`TOOL recall HANDLE PAGE`. Returns (tool id, argument, page). -/
def admitDemo (file : String) (cap : Nat) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let (shown, cut) := Lung.admitText cap 7 text
  IO.println s!"content: {text.length} chars (~{Lung.Llm.estimateTokens text} tokens); cap {cap} chars; truncated: {cut}"
  IO.println s!"admitted: {shown.length} chars (~{Lung.Llm.estimateTokens shown} tokens)"
  IO.println "----- what the model sees -----"
  IO.println ((shown.take 600).toString ++ (if shown.length > 600 then "\n[... demo output clipped ...]" else ""))
  IO.println "----- checks -----"
  let kept := (LungSpec.intake cap text.toList).kept
  IO.println s!"kept <= cap: {decide (kept.length ≤ cap)}"
  IO.println s!"re-admitting the kept units changes nothing: {decide ((LungSpec.intake cap kept).kept = kept)}"
  let pgs := Lung.pageList text (max 1 cap)
  IO.println s!"{pgs.length} pages of <= {cap} chars reassemble the original: {decide (String.join pgs = text)}"
  return 0

/-- `--tool FILE`: drive the read_file tool through the total dispatcher, including the refusals. -/
def readRssKb : IO Nat := do
  let t ← IO.FS.readFile "/proc/self/status"
  for l in t.splitOn "\n" do
    if l.startsWith "VmRSS:" then
      return ((l.drop 6).toString.trimAscii.toString.splitOn " ").head!.toNat!
  return 0

def swarm (n rounds : Nat) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let capN := 8
  -- a steer after each reply keeps an agent going: it stops after ROUNDS replies
  let mk : Beh := .agent (Agent.init 100000000 1000 4000 1000000000 8)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let rss0 ← readRssKb
  let t0 ← IO.monoMsNow
  let mut calls := 0
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN capN rt x
  -- commission everyone (a sibling steer round trip per extra round is modelled as follow-up input)
  for i in [0:n] do
    let a := 3 + i
    rt := ex (.inject a ⟨2, .ref 0 20⟩) rt
    rt := ex (.run a) rt
  for r in [0:rounds] do
    for i in [0:n] do
      let a := 3 + i
      if (rt.llm.getD a none).isSome then
        calls := calls + 1
        -- more rounds: steer one more input while the call is out, so the agent continues after the reply
        if r + 1 < rounds then
          rt := ex (.inject a ⟨2, .ref 0 20⟩) rt
          rt := ex (.run a) rt
        rt := ex (.complete a (.reply (.ref 0 10) 50)) rt
        rt := ex (.run a) rt
        rt := ex (.run 2) rt      -- the steward drains its mailbox
  let t1 ← IO.monoMsNow
  let rss1 ← readRssKb
  let done := (List.range n).countP fun i => match rt.st[3 + i]! with
    | .agent a => a.phase == .done | _ => false
  IO.println s!"swarm: {n} agents, {rounds} round(s): {done} finished, {calls} model calls"
  IO.println s!"time: {t1 - t0} ms ({if t1 > t0 then calls * 1000 / (t1 - t0) else 0} calls/s)"
  IO.println s!"memory: {rss1 - rss0} KB for state ({if n > 0 then (rss1 - rss0) * 1024 / n else 0} bytes/agent, incl. contexts)"
  return if done == n then 0 else 1

/-- `--fleet N PROMPT`: N real agents, each with its own real model call, **in flight at the same time**
(one thread per call); completions are applied as they arrive. Shows that waiting on the model costs
no scheduler time. In-memory (no journal) and no tools: a throughput demonstration. -/
def fleet (n : Nat) (prompt : String) (cp : Option String) (base model key : String) (lim : Lung.Limits) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let mk : Beh := .agent (Agent.init 200000 2000 4000 100000 8)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let store ← IO.mkRef (#[] : Array String)
  let put (t : String) : IO Payload := do
    let h ← store.modifyGet fun a => (a.size, a.push t)
    pure (.ref h ((t.length + 2) / 3))
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN 8 rt x
  let t0 ← IO.monoMsNow
  for i in [0:n] do
    let a := 3 + i
    rt := ex (.inject a ⟨2, ← put s!"{prompt} (agent {i})"⟩) rt
    rt := ex (.run a) rt
  -- start every call at once
  let mut tasks : Array (Nat × Task (Except IO.Error (Except String LungSpec.WireReply.Reply))) := #[]
  for i in [0:n] do
    let a := 3 + i
    if let some req := rt.llm.getD a none then
      let st ← store.get
      let msgs : Array (String × String) := req.context.toArray.filterMap fun
        | .user _ (.ref h _) => some ("user", st[h]!)
        | .assistant (.ref h _) => some ("assistant", st[h]!)
        | _ => none
      tasks := tasks.push (a, ← IO.asTask (prio := .dedicated) (chatReply cp base key (chatBody model lim.maxTokens msgs) lim.httpMs.toUInt32 false))
  IO.eprintln s!"[fleet] {tasks.size} calls in flight at once"
  let mut doneAt : Array Nat := #[]
  let mut pending := tasks
  while !pending.isEmpty do
    let mut still : Array (Nat × Task (Except IO.Error (Except String LungSpec.WireReply.Reply))) := #[]
    let mut progressed := false
    for (a, t) in pending do
      if (← IO.hasFinished t) then
        progressed := true
        let r : Completion ← match t.get with
          | .error e => pure (.failed (Lung.classifyError (toString e)).1)
          | .ok answer => match answer with
            | .error _ => pure (.failed ⟨.output, none⟩)
            | .ok r => do pure (.reply (← put r.content) r.cost)
        rt := ex (.complete a r) rt
        rt := ex (.run a) rt
        rt := ex (.run 2) rt
        doneAt := doneAt.push ((← IO.monoMsNow) - t0)
      else still := still.push (a, t)
    pending := still
    if !progressed then IO.sleep 5
  let t1 ← IO.monoMsNow
  let done := (List.range n).countP fun i => match rt.st[3 + i]! with
    | .agent a => a.phase == .done | _ => false
  IO.println s!"fleet: {n} agents, {done} finished, wall {t1 - t0} ms (first reply at {doneAt.getD 0 0} ms, last at {doneAt.getD (doneAt.size - 1) 0} ms)"
  return if done == n then 0 else 1

/-- `--ingress N`: route N synthetic environment events through the spec's `route` (admission policy, then
pass-through to subscribed workers, then the router) and count what reached a model. Five sources: 0-2
respond-to-explicit-only (chat), 3 candidate (CI), 4 ignored (a noisy bot); 50 threads, 12 of them owned. -/
def ingressDemo (n : Nat) : IO UInt32 := do
  let pol : LungSpec.Policy := fun s => if s ≤ 2 then .explicitOnly else if s == 3 then .candidate else .ignore
  let router : Nat := 1
  -- workers 100.. each subscribe to one owned thread (threads 0..11); thread 5 is also followed by worker 200
  let subs : LungSpec.Subs := fun th =>
    if th < 12 then (if th == 5 then [100 + th, 200] else [100 + th]) else []
  let mut seed : Nat := 12345
  let next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
  let mut dropped := 0
  let mut fast := 0
  let mut slow := 0
  let mut baseline := 0          -- model decisions if every event went through the router
  let t0 ← IO.monoMsNow
  for _ in [0:n] do
    seed := next seed; let src := (seed / 65536) % 5
    seed := next seed; let th := (seed / 65536) % 50
    seed := next seed; let expl := (seed / 65536) % 10 == 0     -- 1 in 10 addresses the agent
    let t : LungSpec.Trigger := ⟨src, th, expl, .ref 0 20⟩
    baseline := baseline + 1
    match LungSpec.route pol subs router t with
    | [] => dropped := dropped + 1
    | [r] => if r == router then slow := slow + 1 else fast := fast + 1
    | _ => fast := fast + 1
  let t1 ← IO.monoMsNow
  IO.println s!"ingress: {n} events in {t1 - t0} ms"
  IO.println s!"  dropped by the fast path (no model, no wake): {dropped} ({dropped * 100 / n}%)"
  IO.println s!"  passed straight to subscribed workers (no router call): {fast}"
  IO.println s!"  reached the router (one model decision each): {slow}"
  IO.println s!"  router decisions avoided vs sending everything to the router: {baseline - slow} of {baseline} ({(baseline - slow) * 100 / baseline}%)"
  return 0

/-- `--watchdog N`: N mock agents, every fifth one hung (its model call never returns). A virtual clock ticks every
500 ms; the watchdog (spec `Watchdog.lean`) observes progress, steers a stalled worker twice, then cancels it, and the
runtime aborts the hung call. Shows hung agents being found and ended while healthy ones are untouched. -/
def watchdogDemo (n : Nat) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let mk : Beh := .agent (Agent.init 100000000 1000 4000 1000000000 8)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN 8 rt x
  let hung (i : Nat) : Bool := i % 5 == 0
  for i in [0:n] do
    rt := ex (.inject (3 + i) ⟨2, .ref 0 20⟩) rt
    rt := ex (.run (3 + i)) rt
  let mut nudges : Array Nat := Array.replicate n 0
  let mut since : Array Nat := Array.replicate n 0
  let mut lastProg : Array Nat := Array.replicate n 0
  let (stallMs, maxNudges, period) := (2000, 2, 500)
  let mut steers := 0
  let mut cancels := 0
  let mut escal := 0
  let mut now := 0
  let mut lastTick := 0
  -- healthy agents reply within 100 ms of the start
  for tickNo in [0:40] do
    now := tickNo * 100
    if now == 100 then
      for i in [0:n] do
        if !hung i && (rt.llm.getD (3 + i) none).isSome then
          rt := ex (.complete (3 + i) (.reply (.ref 0 10) 50)) rt
          rt := ex (.run (3 + i)) rt
          rt := ex (.run 2) rt
    if LungSpec.shouldTick now lastTick period then
      lastTick := now
      for i in [0:n] do
        let a := 3 + i
        let (prog, running) := match rt.st[a]! with
          | .agent ag => (ag.ctx.length, ag.phase == .awaitLlm) | _ => (0, false)
        if prog != lastProg[i]! then lastProg := lastProg.set! i prog; since := since.set! i now
        let o : LungSpec.Obs := ⟨a, running, prog, since[i]!, nudges[i]!⟩
        match LungSpec.judge now stallMs maxNudges o with
        | some (.steer _) =>
          steers := steers + 1; nudges := nudges.modify i (· + 1)
          rt := ex (.inject a ⟨2, .ref 0 5⟩) rt; rt := ex (.run a) rt
        | some (.cancel _) =>
          cancels := cancels + 1; nudges := nudges.modify i (· + 1)
          rt := ex (.cancel a) rt; rt := ex (.run a) rt
          rt := ex (.complete a (.failed ⟨.interrupted, none⟩)) rt   -- the runtime aborts the hung call
          rt := ex (.run a) rt; rt := ex (.run 2) rt
        | some (.escalate _) => escal := escal + 1
        | none => pure ()
  let finished := (List.range n).countP fun i => match rt.st[3 + i]! with | .agent ag => ag.phase == .done | _ => false
  let ended := (List.range n).countP fun i => match rt.st[3 + i]! with | .agent ag => ag.phase == .failed | _ => false
  let hungN := (List.range n).countP hung
  IO.println s!"watchdog: {n} agents ({hungN} hung); {finished} finished normally, {ended} ended by the watchdog"
  IO.println s!"  steers {steers}, cancels {cancels}, escalations {escal}; stall limit {stallMs} ms, ticks every {period} ms (virtual time)"
  return if finished + ended == n then 0 else 1

/-- `--speculate N`: N speculative runs against a counter world, each a few reversible effects (add d / subtract d),
paid from a speculation budget; a third are delivered, the rest discarded. Checks the spec's guarantees on the real
functions: a discarded run leaves the world exactly as it was, nothing irreversible is admitted, the budget is never
overdrawn. -/
def speculateDemo (n : Nat) : IO UInt32 := do
  let mkRev (d : Int) : LungSpec.Rev Int :=
    { run := (· + d), undo := (· - d), inv := by intro s; omega }
  let mut world : Int := 1000
  let mut budget := n * 2           -- room for about two thirds of the runs
  let mut delivered := 0
  let mut discarded := 0
  let mut refusedBudget := 0
  let mut refusedIrrev := 0
  let mut bad := 0
  for i in [0:n] do
    let es : List (LungSpec.Rev Int) := [mkRev (i + 1), mkRev (-3), mkRev 7]
    -- every ninth run tries an irreversible step: it must be refused outright
    if i % 9 == 8 then
      match LungSpec.specAdmit .irreversible budget 1 with
      | none => refusedIrrev := refusedIrrev + 1
      | some _ => bad := bad + 1
    match LungSpec.specAdmit .reversible budget 3 with
    | none => refusedBudget := refusedBudget + 1
    | some b' =>
      budget := b'
      if i % 3 == 0 then
        world := LungSpec.settleSpec es world .delivered
        delivered := delivered + 1
      else
        let before := world
        world := LungSpec.settleSpec es world .discarded
        if world != before then bad := bad + 1
        discarded := discarded + 1
  IO.println s!"speculation: {n} runs: {delivered} delivered, {discarded} discarded, {refusedBudget} refused for budget, {refusedIrrev} irreversible attempts refused"
  IO.println s!"  budget left {budget} (never overdrawn); violations of the spec's guarantees: {bad}"
  return if bad == 0 then 0 else 1

/-- The owners' standing instructions for the workspace (`Lung.Instructions`): every `AGENTS.md` from the filesystem root down
to the workspace, outermost first, then (in the python modes) the skills found along the same path. Files the harness names in
`LUNG_ORIENT_FILES` are included too (duplicates dropped). The result is appended to the system text, which is persisted as
the journal's first record, so it stays the same byte for byte for the whole run and across restarts. `LUNG_ORIENT=0` turns
it off, `LUNG_SKILLS=0` turns off the skills. -/
def main (args : List String) : IO UInt32 := do
  if args.head? == some "--fleet" then
    let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
    let routeF ← Lung.Models.resolve (← Lung.Models.thisKind)
    let model := routeF.model
    let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    let cpf := routeF.copilot
    let limF ← Lung.resolveLimits base key model cpf
    return ← fleet ((args.getD 1 "5").toNat!) (args.getD 2 "Say hello.") cpf base model key limF
  if args.head? == some "--ingress" then return ← ingressDemo ((args.getD 1 "100000").toNat!)
  if args.head? == some "--watchdog" then return ← watchdogDemo ((args.getD 1 "1000").toNat!)
  if args.head? == some "--speculate" then return ← speculateDemo ((args.getD 1 "1000").toNat!)
  if args.head? == some "--swarm" then return ← swarm ((args.getD 1 "1000").toNat!) ((args.getD 2 "1").toNat!)
  if args.head? == some "--redact" then
    IO.println (LungSpec.Policy.redactText (args.getD 1 ""))
    return 0
  if args.head? == some "--intake" then return ← admitDemo (args.getD 1 "") ((args.getD 2 "2000").toNat!)
  IO.eprintln "lung-sim: scale and fleet simulations of the verified runtime (not the agent; the agent is lung-agent).\n  --swarm N ROUNDS | --watchdog N | --ingress N | --speculate N | --fleet N PROMPT (real calls) | --intake FILE CAP | --redact TEXT"
  return 2
