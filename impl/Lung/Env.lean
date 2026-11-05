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
import LungSpec.RoleGuard
open LungSpec LungSpec.System Lean

namespace Lung.Interp

/-- A profile, from its limits and how many tools it has (tool names are 1 .. n; 0 is "unknown"). A profile is data: a role is a
different `ports` list, a different system text and different gates, never a different code path. -/
def profileOf (lim : Lung.Limits) (nTools : Nat) (gateRounds : Nat := 0) : Profile :=
  LungSpec.RoleGuard.profileOf lim.window lim.reserve lim.admitCap lim.followCap lim.budget lim.callsPerHour nTools gateRounds

/-- What a run measured (cache coherence, model drift). -/
structure Stats where
  calls : Nat := 0
  prompt : Nat := 0
  cached : Nat := 0
  drift : Nat := 0
  breaks : Nat := 0
  prevCtx : List Block := []
  prevEpoch : Nat := 0

structure Env where
  store   : IO.Ref (Array String)              -- every text, out of line; handle 0 is the system text
  calls   : IO.Ref (Array Lung.Native.Call)    -- the provider's calls, by the machine's call id
  tools   : Array Lung.Ports.ToolPort           -- tool name i+1 is `tools[i]`
  sandbox : Option Lung.Py.Sandbox := none       -- the jail (verify commands run in it)
  spillDir : System.FilePath                     -- where an over-long text is kept whole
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
  stop : IO.Ref (Option String)                              -- the report of a run that was ended at its first write to a read-only path (`LungSpec.Refusal.writeStop`); none while it runs


/-- Store a text (see `Lung.Store.put`). -/
def put (e : Env) (s0 : String) : IO Payload := Lung.Store.put e.store e.journal s0

/-- Excerpt a text bound for the context (see `Lung.Store.excerpt`). -/
def excerpt (e : Env) (out : String) : IO String := do Lung.Store.excerpt e.lim.excerptBytes e.spillDir (← e.store.get).size out

end Lung.Interp
