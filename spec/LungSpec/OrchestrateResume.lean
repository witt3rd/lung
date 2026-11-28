import LungSpec.Reattach
/-! # OrchestrateResume: mid-flight ask/reply, reopenable sessions, and confirmed-exit vs. unverifiable liveness

Orca-inspired orchestration extensions for `lung`, landed as an **unwired** pure specification (decision 0081):
1. **Mid-flight ask/reply & reopenable sessions:** A worker that blocks on `needsClarification` (an ask)
   transitions to `suspended askId` and **preserves** its warm worktree, branch, scratch, and journal
   (`WorkspaceAction.preserveWarm`). When `askAnswered` arrives, `reopenSession` verifies the matching
   `askId` and that the preserved worktree and journal are still present on disk before reopening to `active`.
   Missing artifacts or mismatched/stale asks fail closed.
2. **Confirmed-exit vs. unverifiable liveness before retry:** Before retrying an item, `livenessOf`
   distinguishes `confirmedExited` (authoritative `waitpid` exit status, or `Reattach.verdict = .reap`
   with readable `/proc` and inactive/absent scope) from `confirmedAlive` and `unverifiable`
   (unreadable `/proc`, unknown scope state, or missing PID identity). `retryGate` allows retry
   **if and only if** exit is confirmed (`retry_requires_confirmed_exit`), failing closed against
   split-brain when liveness cannot be verified.

All functions are total and pure over typed data; no I/O, no clocks, no prose heuristics. -/
namespace LungSpec.OrchestrateResume

/-! ## Part A: Mid-flight ask/reply & reopenable sessions (warm cache/worktree preservation) -/

/-- The lifecycle disposition of a worker session with respect to mid-flight asks. -/
inductive SessionDisposition where
  /-- Actively executing or ready to execute a round. -/
  | active
  /-- Blocked mid-flight awaiting an answer to `askId`; warm workspace & journal preserved. -/
  | suspended (askId : String)
  /-- Terminally closed (done, non-resumable block, or abandoned); workspace destroyed. -/
  | closed
  deriving DecidableEq, Repr

/-- What the workspace teardown must do when a round ends. -/
inductive WorkspaceAction where
  /-- Keep worktree, branch, scratch, journal, and build cache intact for session reopening. -/
  | preserveWarm
  /-- Destroy worktree, scratch, and run record (terminal cleanup). -/
  | destroyAll
  deriving DecidableEq, Repr

/-- Whether a round outcome suspends the session for an ask or closes it terminally. -/
def dispositionOnAsk (askId : Option String) : SessionDisposition :=
  match askId with
  | some id => .suspended id
  | none => .closed

/-- Workspace action dictated by the session's disposition: `suspended` preserves warm state; `closed` destroys. -/
def workspaceActionFor : SessionDisposition → WorkspaceAction
  | .active => .preserveWarm
  | .suspended _ => .preserveWarm
  | .closed => .destroyAll

/-- Whether the worktree and scratch must be kept (`true`) or removed (`false`). -/
def keepWarmWorkspace (d : SessionDisposition) : Bool :=
  workspaceActionFor d == .preserveWarm

/-- Artifacts checked on disk before reopening a suspended session. -/
structure ArtifactCheck where
  worktreePresent : Bool
  journalPresent : Bool
  cacheWarm : Bool
  deriving DecidableEq, Repr

/-- Result of attempting to reopen a suspended session upon `askAnswered`. -/
inductive ReopenResult where
  /-- Session reopened to `active`; `warmCache` records whether KV/build cache was warm. -/
  | reopened (warmCache : Bool)
  /-- Session is not suspended for this `askId` (already active, closed, or different ask). -/
  | staleAsk
  /-- Preserved worktree or journal disappeared while suspended; fail closed. -/
  | missingArtifacts
  deriving DecidableEq, Repr

/-- **Reopen decision**: only a `suspended expectedAsk` session with matching `askId` and both
    `worktreePresent` and `journalPresent` true can reopen. -/
def reopenSession (d : SessionDisposition) (incomingAskId : String) (arts : ArtifactCheck) :
    SessionDisposition × ReopenResult :=
  match d with
  | .suspended expectedAsk =>
    if incomingAskId == expectedAsk then
      if arts.worktreePresent && arts.journalPresent then
        (.active, .reopened arts.cacheWarm)
      else
        (.closed, .missingArtifacts)
    else
      (d, .staleAsk)
  | _ => (d, .staleAsk)

/-- **A suspended session always preserves the warm workspace and never destroys it.** -/
theorem suspended_preserves_warm (askId : String) :
    workspaceActionFor (.suspended askId) = .preserveWarm ∧ keepWarmWorkspace (.suspended askId) = true :=
  ⟨rfl, rfl⟩

/-- **A closed session always destroys the workspace.** -/
theorem closed_destroys :
    workspaceActionFor .closed = .destroyAll ∧ keepWarmWorkspace .closed = false :=
  ⟨rfl, rfl⟩

/-- **Reopening succeeds iff suspended on the matching ask with both worktree and journal present.** -/
theorem reopenSession_ok_iff (d : SessionDisposition) (askId : String) (arts : ArtifactCheck) (warm : Bool) :
    reopenSession d askId arts = (.active, .reopened warm) ↔
      d = .suspended askId ∧ arts.worktreePresent = true ∧ arts.journalPresent = true ∧ arts.cacheWarm = warm := by
  cases d with
  | active => simp [reopenSession]
  | closed => simp [reopenSession]
  | suspended expected =>
    unfold reopenSession
    by_cases h1 : askId = expected
    · subst h1
      cases h2 : arts.worktreePresent <;> cases h3 : arts.journalPresent <;> simp
    · simp [h1]
      intro heq
      exact absurd heq.symm h1

/-- **Missing artifacts fail closed**: if either worktree or journal is absent, a matching ask closes rather than reopening. -/
theorem reopenSession_missing_closes (expected : String) (arts : ArtifactCheck)
    (hmiss : arts.worktreePresent = false ∨ arts.journalPresent = false) :
    reopenSession (.suspended expected) expected arts = (.closed, .missingArtifacts) := by
  unfold reopenSession
  rcases hmiss with h | h <;> simp [h]

/-- **Mismatched or non-suspended asks leave disposition unchanged and return `staleAsk`.** -/
theorem reopenSession_stale_keeps (d : SessionDisposition) (askId : String) (arts : ArtifactCheck)
    (h : ∀ expected, d = .suspended expected → askId ≠ expected) :
    reopenSession d askId arts = (d, .staleAsk) := by
  cases d with
  | active => rfl
  | closed => rfl
  | suspended expected =>
    have hne : askId ≠ expected := h expected rfl
    simp [reopenSession, hne]

/-! ## Part B: Confirmed-exit vs. unverifiable liveness before retry -/

/-- State of the worker's systemd scope (if configured on the host). -/
inductive ScopeState where
  /-- Confirmed inactive / no live processes remain in the scope. -/
  | inactive
  /-- Scope still exists and holds active processes. -/
  | active
  /-- Scope status could not be queried (e.g., D-Bus/systemctl error). -/
  | unknown
  deriving DecidableEq, Repr

/-- Why worker liveness could not be verified. -/
inductive UnverifiableReason where
  /-- `/proc/<pid>/stat` could not be read due to an I/O or permission error (not `ENOENT`). -/
  | procUnreadable
  /-- The worker host could not be reached. -/
  | hostUnreachable
  /-- Systemd scope query failed or returned unparseable output. -/
  | scopeQueryFailed
  /-- Run record has no PID yet (too young to confirm dead or alive). -/
  | missingIdentity
  deriving DecidableEq, Repr

/-- Classified liveness of a previous worker attempt. -/
inductive ProcLiveness where
  /-- Authoritatively confirmed dead (`waitpid` status, or `ENOENT`/zombie/start-mismatch with no active scope). -/
  | confirmedExited (exitCode : Option Nat)
  /-- Confirmed still running (PID alive with matching start time, or active scope). -/
  | confirmedAlive
  /-- Liveness cannot be verified; retrying risks split-brain. -/
  | unverifiable (why : UnverifiableReason)
  deriving DecidableEq, Repr

/-- Decision of the pre-retry liveness gate. -/
inductive RetryDecision where
  /-- Safe to retry / re-deliver: previous worker is confirmed exited. -/
  | allowRetry
  /-- Do not retry: previous worker is still alive. -/
  | waitAlive
  /-- Fail closed: do not retry because previous worker's liveness is unverifiable. -/
  | holdUnverifiable (why : UnverifiableReason)
  deriving DecidableEq, Repr

/-- **Classify worker liveness from typed observations.**
    - `waitStatus`: authoritative exit code from `waitpid`/`tryWait` (`some code` => `confirmedExited`).
    - `hostReachable`: whether the worker host is reachable.
    - `procReadOk`: `true` if `/proc` was readable (including `ENOENT` => `proc = none`), `false` on I/O error.
    - `record`, `proc`: `Reattach.Record` and parsed `Reattach.Proc` (`none` when `ENOENT`).
    - `scope`: `none` if host has no `scope_slice`, else `some ScopeState`. -/
def livenessOf
    (waitStatus : Option Nat)
    (hostReachable : Bool)
    (procReadOk : Bool)
    (record : Reattach.Record)
    (proc : Option Reattach.Proc)
    (scope : Option ScopeState) : ProcLiveness :=
  match waitStatus with
  | some code => .confirmedExited (some code)
  | none =>
    if !hostReachable then .unverifiable .hostUnreachable
    else if !procReadOk then .unverifiable .procUnreadable
    else
      match Reattach.verdict record proc with
      | .skip => .unverifiable .missingIdentity
      | .leave => .confirmedAlive
      | .reap =>
        match scope with
        | none => .confirmedExited none
        | some .inactive => .confirmedExited none
        | some .active => .confirmedAlive
        | some .unknown => .unverifiable .scopeQueryFailed

/-- **The pre-retry gate**: allows retry **only** on `confirmedExited`. -/
def retryGate : ProcLiveness → RetryDecision
  | .confirmedExited _ => .allowRetry
  | .confirmedAlive => .waitAlive
  | .unverifiable why => .holdUnverifiable why

/-- **Retry is allowed if and only if exit is confirmed.** -/
theorem retry_requires_confirmed_exit (l : ProcLiveness) :
    retryGate l = .allowRetry ↔ ∃ code, l = .confirmedExited code := by
  cases l with
  | confirmedExited c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
  | confirmedAlive => simp [retryGate]
  | unverifiable w => simp [retryGate]

/-- **Unverifiable liveness never allows retry.** -/
theorem unverifiable_never_retries (why : UnverifiableReason) :
    retryGate (.unverifiable why) ≠ .allowRetry := by
  simp [retryGate]

/-- **A live worker never allows retry.** -/
theorem alive_never_retries :
    retryGate .confirmedAlive ≠ .allowRetry := by
  simp [retryGate]

/-- **An authoritative `waitpid` exit status always allows retry.** -/
theorem wait_status_allows_retry (code : Nat) (hr hp : Bool) (r : Reattach.Record)
    (p : Option Reattach.Proc) (sc : Option ScopeState) :
    retryGate (livenessOf (some code) hr hp r p sc) = .allowRetry := by
  simp [livenessOf, retryGate]

/-- **Unreachable host (without `waitpid`) never allows retry.** -/
theorem unreachable_host_never_retries (hp : Bool) (r : Reattach.Record)
    (p : Option Reattach.Proc) (sc : Option ScopeState) :
    retryGate (livenessOf none false hp r p sc) = .holdUnverifiable .hostUnreachable := by
  simp [livenessOf, retryGate]

/-- **Unreadable `/proc` (without `waitpid`) never allows retry.** -/
theorem unreadable_proc_never_retries (r : Reattach.Record)
    (p : Option Reattach.Proc) (sc : Option ScopeState) :
    retryGate (livenessOf none true false r p sc) = .holdUnverifiable .procUnreadable := by
  simp [livenessOf, retryGate]

/-- **Unknown scope state (without `waitpid`) never allows retry.** -/
theorem unknown_scope_never_retries (r : Reattach.Record) (p : Option Reattach.Proc)
    (hreap : Reattach.verdict r p = .reap) :
    retryGate (livenessOf none true true r p (some .unknown)) = .holdUnverifiable .scopeQueryFailed := by
  simp [livenessOf, hreap, retryGate]

/-- **Confirmed `ENOENT` (or dead PID) with inactive scope allows retry.** -/
theorem dead_proc_inactive_scope_allows_retry (r : Reattach.Record) (p : Option Reattach.Proc)
    (hreap : Reattach.verdict r p = .reap) :
    retryGate (livenessOf none true true r p (some .inactive)) = .allowRetry := by
  simp [livenessOf, hreap, retryGate]

/-! ## Non-vacuity witnesses -/

example :
    let (d1, r1) := reopenSession (dispositionOnAsk (some "ask-1")) "ask-1" ⟨true, true, true⟩
    d1 = .active ∧ r1 = .reopened true := by decide

example :
    reopenSession (.suspended "ask-1") "ask-2" ⟨true, true, true⟩ = (.suspended "ask-1", .staleAsk) ∧
    reopenSession (.suspended "ask-1") "ask-1" ⟨false, true, true⟩ = (.closed, .missingArtifacts) := by decide

example :
    retryGate (livenessOf (some 137) false false ⟨none, none, 0⟩ none (some .unknown)) = .allowRetry ∧
    retryGate (livenessOf none true true ⟨some 7, some 99, 10⟩ none (some .inactive)) = .allowRetry ∧
    retryGate (livenessOf none true false ⟨some 7, some 99, 10⟩ none (some .inactive)) = .holdUnverifiable .procUnreadable ∧
    retryGate (livenessOf none false true ⟨some 7, some 99, 10⟩ none (some .inactive)) = .holdUnverifiable .hostUnreachable ∧
    retryGate (livenessOf none true true ⟨some 7, some 99, 10⟩ (some ⟨'S', 99⟩) (some .active)) = .waitAlive ∧
    retryGate (livenessOf none true true ⟨some 7, some 99, 10⟩ none (some .unknown)) = .holdUnverifiable .scopeQueryFailed := by
  decide

end LungSpec.OrchestrateResume
