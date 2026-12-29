import LungSpec.ChatTrace
import LungSpec.QueryableMemory
import LungSpec.DurablePlan
import LungSpec.MemoryRetain

/-! Story 4.1.2: “one completed round is archived once and a retried delivery does not
repeat it.” A trusted launcher assigns a fresh, single-principal session. The signed
journal is the source of retries. Prospecta's epochs.put contract must implement
keyed replay, enforce confinement and report the projection truthfully. A receipt
is not a guarantee of future availability. No note, reflection or raw wire grant. -/
namespace LungSpec.RoundArchive
open LeanJson.Compat

structure Grant where
  bank : String
  agent : String
  session : String
  principal : String
  deriving DecidableEq

/-- No inferred audience, note write authority or fallback to shared. -/
def grant (w : Option MemoryWiring.Wiring) (profile : Option String) : Except String (Option Grant) := do
  let some x := w | return none
  let .ok j := Json.parse (profile.getD "") | throw "missing memory profile"
  let .ok a := j.getObjVal? "round_archive" | return none
  let g : Grant := ⟨jstr a "bank", jstr a "agent_id", jstr a "session_id", jstr a "principal"⟩
  unless x.config.on && !x.config.zdr && x.config.banks == [g.bank] &&
      [g.bank,g.agent,g.session,g.principal].all (fun s => !s.trimAscii.isEmpty && !s.contains '\x00') do
    throw "round_archive requires a single attached bank and explicit identity, session and principal; ZDR unsupported"
  return some g

def binding (g : Grant) (s : MemoryRun.Settings) : String :=
  (Json.str (DurablePlan.sha256Hex (Json.arr (#[s.url,s.tokenEnv,g.bank,g.agent,g.session,g.principal].map Json.str)).compress)).compress

def bindings (es : List Entry) := es.filterMap fun
  | .record "archive.binding" k => some k
  | _ => none

structure Round where
  seq : Nat
  question : String
  answer : String
  deriving DecidableEq, Repr

/-- Only a final reply from the same answered turn. Tool calls invalidate interim
assistant text. Notices, tool data and reasoning are never transcript content. -/
def rounds (events : List ChatTrace.ChatEvent) : List Round := Id.run do
  let mut user : Option (Nat × String) := none
  let mut reply : Option (Nat × String) := none
  let mut out := []
  for e in events do
    match e.body with
    | .user s => user := some (e.turn,s); reply := none
    | .assistant s => reply := some (e.turn,s)
    | .toolCall .. | .toolResult .. => reply := none
    | .turnEnd .answered _ =>
      if let (some (u,q), some (v,a)) := (user,reply) then
        if u > 0 && u == e.turn && v == u && !q.isEmpty && !a.isEmpty then
          out := Round.mk (u-1) q a :: out
      user := none; reply := none
    | .turnEnd .. | .refusal .. => user := none; reply := none
    | _ => pure ()
  return out.reverse

private def pair : List ChatTrace.ChatEvent := [⟨1,1,.user "q"⟩,⟨2,1,.assistant "a"⟩]
example : rounds pair = [] := by decide +kernel
example : rounds (pair ++ [⟨3,1,.turnEnd .answered none⟩]) = [⟨0,"q","a"⟩] := by decide +kernel
example : rounds (pair ++ [⟨3,1,.toolCall "i" "t" "args"⟩,⟨4,1,.turnEnd .answered none⟩]) = [] := by decide +kernel

/-- One reader and coordinate for both storage and retrieval. The launcher
supplies the identity; the service independently bounds this request. -/
def accessFields (g : Grant) (n : Nat) : List (String × Json) := [
  ("bank",.str g.bank),("agent_id",.str g.agent),("session_id",.str g.session),("epoch_seq",toJson n),
  ("acl",Json.mkObj [("principal",.str g.principal),("authorized_scopes",.arr #[]),("allow_shared",.bool false)])]

def readRequest (g : Grant) (n : Nat) := Json.mkObj (accessFields g n)

def request (g : Grant) (r : Round) : Json :=
  let turns : List QueryableMemory.EpochTurn := [⟨"user",r.question,0⟩,⟨"assistant",r.answer,1⟩]
  Json.mkObj <| accessFields g r.seq ++ [("op",.str "epoch_put"),("visibility_scope",.str "confined"),
    ("acl_principals",.arr #[.str g.principal]),("turns",.arr (turns.map (·.toJson)).toArray),
    ("provenance_refs",.arr #[Json.mkObj [("source_key",.str (DurablePlan.sha256Hex
      (Json.arr (#[g.bank,g.agent,g.session,toString r.seq,r.question,r.answer].map Json.str)).compress))]])]

/-- Both paths require the same identity, active projection and complete text pair. -/
def matchesEpoch (g : Grant) (r : Round) (j : Json) : Bool :=
  (j.getObjVal? "acl_principals").toOption == some (.arr #[.str g.principal]) &&
  jstr j "bank_id" == g.bank && jstr j "agent_id" == g.agent && jstr j "session_id" == g.session &&
  jreq j "epoch_seq" == some r.seq && jstr j "visibility_scope" == "confined" &&
  jstr j "standing" == "active" && jstr j "skeletal_text" == s!"[user#0] {r.question}\n[assistant#1] {r.answer}"

/-- Prospecta docs/queryable-memory.md: storage alone is not confirmation. -/
def confirmed (g : Grant) (r : Round) (j : Json) : Bool :=
  (jstr j "outcome" == "created" || jstr j "outcome" == "replayed") &&
    (j.getObjVal? "readback").toOption == some (.bool true) && matchesEpoch g r j

theorem confirmation_readback (g : Grant) (r : Round) (j : Json) (h : confirmed g r j = true) :
    (j.getObjVal? "readback").toOption = some (.bool true) ∧ matchesEpoch g r j = true := by
  simp only [confirmed, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2,h.2⟩

theorem same_audience (g : Grant) (r : Round) (j : Json) (h : matchesEpoch g r j = true) :
    jstr j "bank_id" = g.bank ∧ (j.getObjVal? "acl_principals").toOption = some (.arr #[.str g.principal]) := by
  simp only [matchesEpoch, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1⟩

theorem confirmed_confined (g : Grant) (r : Round) (j : Json) (h : confirmed g r j = true) :
    jstr j "visibility_scope" = "confined" ∧ jreq j "epoch_seq" = some r.seq := by
  have hm := (confirmation_readback g r j h).2
  simp only [matchesEpoch, Bool.and_eq_true, beq_iff_eq] at hm
  exact ⟨hm.1.1.2,hm.1.1.1.2⟩

private def sample : Json := Json.mkObj [("outcome","replayed"),("bank_id","b"),("agent_id","a"),
  ("readback",.bool true),("acl_principals",.arr #["p"]),
  ("session_id","s"),("epoch_seq",0),("visibility_scope","confined"),("standing","active"),
  ("skeletal_text","[user#0] q\n[assistant#1] a")]
example : confirmed ⟨"b","a","s","p"⟩ ⟨0,"q","a"⟩ sample = true := by decide +kernel

/-- Only the provider's confirmation discharges a round. An interruption before
that append leaves the original key and payload due. -/
def pending (es : List Entry) (rs : List Round) : List Round :=
  let done := es.filterMap fun
    | .record "archive.confirmed" seq | .record "archive.refused" seq => some seq
    | _ => none
  rs.filter fun r => !done.contains (toString r.seq)

theorem confirmed_not_pending (es : List Entry) (rs : List Round) (r : Round) :
    r ∉ pending (es ++ [.record "archive.confirmed" (toString r.seq)]) rs := by
  simp [pending, List.filterMap_append]

/-- 4.1.2: recording uncertainty never discharges an obligation or changes its payload. -/
theorem pending_retry (es : List Entry) (rs : List Round) (seq : String) :
    pending (es ++ [.record "archive.pending" seq]) rs = pending es rs := by
  simp [pending, List.filterMap_append]

inductive Phase where
  | fresh
  | resume (entries : List Entry)
  | flush

/-- A grant is fixed before the first delivery. Missing, changed or retroactively
added grants cannot authorize export of an existing journal. -/
def aligned (es : List Entry) (expected : Option String) : Bool := bindings es == expected.toList

theorem aligned_exact (es : List Entry) (expected : Option String) (h : aligned es expected = true) :
    bindings es = expected.toList := by simpa [aligned] using h

example : aligned [.record "archive.binding" "one"] (some "one") = true := by decide
example : aligned [] (some "new") = false := by decide

/-- Only transport uncertainty is replayed, using the memory port's existing
classification. Refused or malformed receipts never count as successful storage. -/
def disposition (g : Grant) (r : Round) (cfg : MemoryPlan.Config) (response : Except String (Option Json)) : String :=
  match response with
  | .ok receipt => if receipt.any (confirmed g r) then "archive.confirmed" else "archive.refused"
  | .error err => match MemoryRetain.delivery cfg (.error err) with
    | .error _ => "archive.pending"
    | .ok _ => "archive.refused"

/-- Only a decoded matching storage receipt can be recorded as confirmation. -/
theorem confirmation_requires_receipt (g : Grant) (r : Round) (cfg : MemoryPlan.Config)
    (response : Except String (Option Json)) (h : disposition g r cfg response = "archive.confirmed") :
    ∃ j, response = .ok (some j) ∧ confirmed g r j = true := by
  cases response with
  | error err => simp only [disposition] at h; split at h <;> contradiction
  | ok receipt => cases receipt <;> simp [disposition] at h ⊢; exact h

example : disposition ⟨"b","a","s","p"⟩ ⟨0,"q","a"⟩ ⟨true,false,["b"],none⟩
    (.ok (some sample)) = "archive.confirmed" := by decide +kernel

/-- Removing a story grant must not reopen the same journal with unrestricted
writes, including replay. Preserve the original non-story binding. -/
def scopeKey (g : Grant) (x : MemoryWiring.Wiring) : String :=
  match x.stories with
  | none => binding g x.settings
  | some s => (Json.arr #[.str (binding g x.settings), toJson s.paths]).compress

def checkpoint {m : Type → Type} [Monad m] (phase : Phase) (chat signed : Bool)
    (w : Option MemoryWiring.Wiring) (profile : Option String) (read : m (List Entry))
    (append : Entry → m Unit) (connect : MemoryRun.Settings → m (MemoryRun.PostM m))
    (warn : String → m Unit) : m (Except String Unit) := do
  let denied := Except.error "round archive: signed chat grant does not match journal"
  let .ok grant? := grant w profile | return .error "round archive: invalid memory grant"
  let some g := grant? | do
    if let .resume es := phase then
      unless aligned es none do return denied
    return .ok ()
  let some x := w | return denied
  unless chat && signed do return denied
  let key := scopeKey g x
  match phase with
  | .fresh => append (.record "archive.binding" key)
  | .resume es => unless aligned es (some key) do return denied
  | .flush =>
    let es ← read
    unless aligned es (some key) do return denied
    let post ← connect x.settings
    for r in pending es (rounds (ChatTrace.events es)) do
      let response ← post (request g r).compress
      let outcome := disposition g r x.config (response.map fun text => (Json.parse text).toOption)
      append (.record outcome (toString r.seq))
      if outcome != "archive.confirmed" then warn s!"[memory] {outcome} epoch={r.seq}"
  return .ok ()

/-- Capture one immutable grant for both sides of the turn. An unbound journal
can continue without archival, but cannot acquire a grant after the fact. -/
def prepare {m : Type → Type} [Monad m] (prior : Option (List Entry)) (chat signed : Bool)
    (w : Option MemoryWiring.Wiring) (profile : Option String) (read : m (List Entry))
    (append : Entry → m Unit) (connect : MemoryRun.Settings → m (MemoryRun.PostM m))
    (warn : String → m Unit) : m (Except String (m Unit)) := do
  let run := fun phase => checkpoint phase chat signed w profile read append connect warn
  match ← run (prior.map Phase.resume |>.getD .fresh) with
  | .error msg => return .error msg
  | .ok () => return .ok (do
      if let .error msg ← run .flush then warn msg)

end LungSpec.RoundArchive
