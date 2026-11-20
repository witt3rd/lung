import Lean.Data.Json
import LungSpec
import Lung.Llm
import Lung.Python
import Lung.Limits
import LungSpec.Policy
import Lung.Jnl
import Lung.InboxPort
import Lung.Verifier
import Lung.Ports
import Lung.Models
import Lung.Store
import Lung.Spend
import LungSpec.RoleGuard
open LungSpec LungSpec.System Lean

namespace Lung.Interp

/-- A profile, from its limits and how many tools it has (tool names are 1 .. n; 0 is "unknown"). A profile is data: a role is a
different `ports` list, a different system text and different gates, never a different code path. -/
def profileOf (lim : Lung.Limits) (nTools : Nat) (gateRounds : Nat := 0) (finishTool : Nat := 0) : Profile :=
  { LungSpec.RoleGuard.profileOf lim.ctxLimit lim.reserve lim.admitCap lim.followCap
      (LungSpec.RoleGuard.budgetOf lim.spend.isSome lim.budget) lim.callsPerHour nTools gateRounds with finishTool }

/-- What a run measured (cache coherence, model drift). -/
structure Stats where
  calls : Nat := 0
  prompt : Nat := 0
  cached : Nat := 0
  drift : Nat := 0
  breaks : Nat := 0
  prevCtx : List Block := []
  prevEpoch : Nat := 0
  lastEnd : Nat := 0     -- the monotonic ns at which the previous model response was complete (0: none yet): the per-call numbers' clock
  tools : LungSpec.CallNumbers.Tools := .none   -- the tools run since then (the next call's record carries them)
  gateMs : Nat := 0      -- wall ms of gates run since then (a record of their own)
  steered : Nat := 0     -- the edit-milestone notices shown so far (`LungSpec.EditSteer.edit`)
  lastUsage : Option VbmLlm.OpenAI.Usage := none    -- the usage report of the last model reply (the money account's counts, decision 0032)
  lastReported : Option VbmLlm.Amount := none       -- the cost the last reply's provider reported (`usage.cost`), as it wrote it; none when it reported none

structure Env where
  store   : IO.Ref (Array String)              -- every text, out of line; handle 0 is the system text
  calls   : IO.Ref (Array Lung.Native.Call)    -- the provider's calls, by the machine's call id
  tools   : Array Lung.Ports.ToolPort           -- tool name i+1 is `tools[i]`
  toolDecls : List VbmLlm.OpenAI.Tool           -- their declarations as the request writes them, made once for the run (`LungSpec.WireRequest.toolList` of the schemas)
  sandbox : Option Lung.Py.Sandbox := none       -- the jail (verify commands run in it)
  pump    : IO (List String) := pure []          -- messages from outside (members that finished): moved into the inbox
  lim     : Lung.Limits
  model   : String
  base    : String
  key     : String
  cp      : Option String
  sysText : String
  journal : Option Lung.Jnl.Journal := none     -- every input event and every stored text is recorded here first
  crashAfter : Option Nat := none               -- test hook: die right after the n-th persisted event, before its effects
  persisted : IO.Ref Nat
  stats : IO.Ref Stats
  inbox : Option Lung.InboxPort.Backend := none   -- where the commissioner (or anyone) steers this agent
  seen : IO.Ref (List String)                      -- inbox ids already recorded in the journal
  gate : Option Lung.Verifier.Cfg := none                    -- the verifier's checks (the policy around them is the machine's)
  stop : IO.Ref (Option VbmWork.Outcome)            -- the outcome of a run that was ended at its first write to a read-only path (`LungSpec.Outcome.writeStopOutcome`); none while it runs
  reasoning : Option Lung.Reasoning.Cfg := none                 -- where the model's reasoning text is kept beside the journal (`LUNG_REASONING_LOG=1`, decision 0021); never part of the context
  editSteer : Bool := false                                  -- the edit-milestone notice experiment is on (`LUNG_EDIT_STEER=1`, off by default; `LungSpec.EditSteer`)
  outcomes : Bool := false                                   -- the typed-outcome contract is on (`LungSpec.Outcome.enabled`): the final call keeps its tools, `finish` ends the run
  reminders : IO.Ref LungSpec.Outcome.Reminders   -- the one no-finish reminder the harness may give (`LungSpec.Outcome.noFinishStep`); it only goes from `none` to `one`
  reported : IO.Ref (Bool)                        -- has the run ended (`HostDrive.firstReport`)? a run that ended reminds nobody
  session : Bool := false                                    -- the session switch is on (`LungSpec.SessionRound.on`, `LUNG_SESSION=1`, solo agents only): `finish` ends THIS PROCESS's round, not the run
  replyEnds : Bool := false                                  -- a plain reply ends the round as `finish done` does (`LungSpec.SessionRound.replyEnds`, `LUNG_REPLY_ENDS_ROUND=1`, only with the session switch; off by default)
  money : IO.Ref Lung.Spend.Ctx   -- the run's exact spend (decision 0032, `LUNG_SPEND=1`): the account and the extensions the judge granted; off, it never moves
  intent : String := ""                                       -- the item's INTENT: the first message of the run, as it was given (what a checkpoint's judge reads, `LungSpec.SpendQuestions.taskKey`)


/-- Write a per-call number (`LungSpec.CallNumbers`, a record beside the chain: no event, no replay) to the journal; a run without one keeps none. -/
def note (e : Env) (r : LungSpec.CallNumbers.Rec) : IO Unit := do
  if let some j := e.journal then j.append r.toEntry

/-- Store a text (see `Lung.Store.put`). -/
def put (e : Env) (s0 : String) : IO Payload := Lung.Store.put e.store e.journal s0 (e.sandbox.map (·.cfg.store / "handles"))

/-- Excerpt a text bound for the context, the output of `tool` (see `Lung.Store.excerpt`: the whole is stored, the context shows head and tail under the fixed budget). -/
def excerpt (e : Env) (tool : String) (out : String) : IO String := Lung.Store.excerpt tool e.lim.excerptBytes e.store e.journal out (e.sandbox.map (·.cfg.store / "handles"))

end Lung.Interp
