import LungSpec.RoundArchive
import LungSpec.JournalDrive
import LungSpec.SessionRound

/-! 4.1.2, docs/mission-reconciliation.md, Native Being dependency audit:
“preserve prior authorized context, archive only new turns under unused coordinates”.
The operator must establish the audience of the entire existing context BEFORE
binding. The pinned head identifies the reviewed bytes; it cannot infer consent.
The caller holds the writer fence from signed inspection through durable append. -/
namespace LungSpec.ArchiveHandoff
open LeanJson.Compat

def isBoundary : Entry → Bool
  | .record "archive.binding" _ => true
  | _ => false

/-- Rebuild the archive projection from the suffix alone. In particular it cannot
resolve payload handles from before handoff. Chat itself still sees the full log. -/
def suffix (es : List Entry) : List Entry :=
  (es.dropWhile fun e => !isBoundary e).drop 1

theorem suffix_exact (prior later : List Entry) (key : String)
    (h : ∀ e ∈ prior, isBoundary e = false) :
    suffix (prior ++ [.record "archive.binding" key] ++ later) = later := by
  induction prior with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simpa [suffix, List.dropWhile, he] using hs

example : suffix [Session.roundRecord (.done []), .record "archive.binding" "key", .put 17 "new"] =
    [.put 17 "new"] := rfl

/-- Distinguish an adopted binding from a fresh one. A runtime that only knows
fresh bindings must refuse continuation, not re-export the entire prefix. -/
def adopted (key : String) := (Json.mkObj [("forward", .str key)]).compress

/-- Only the archive projection sees this view. A wrong key or a second binding
is passed through unchanged to the existing fail-closed alignment check. -/
def view (key : String) (es : List Entry) : List Entry :=
  if RoundArchive.aligned es (some (adopted key)) then .record "archive.binding" key :: suffix es
  else es

theorem view_exact (key : String) (es : List Entry) (h : RoundArchive.aligned es (some (adopted key)) = true) :
    view key es = .record "archive.binding" key :: suffix es := by simp [view,h]

example : RoundArchive.aligned [.record "archive.binding" (adopted "k")] (some (adopted "k")) = true := by
  simp [RoundArchive.aligned, RoundArchive.bindings]

/-- The projection on an adopted journal is independent of every pre-handoff
record, including all stored text, not just the pre-handoff turn numbers. -/
theorem forward_only (prior later : List Entry) (key : String)
    (clean : ∀ e ∈ prior, isBoundary e = false)
    (single : RoundArchive.aligned (prior ++ [.record "archive.binding" (adopted key)] ++ later)
      (some (adopted key)) = true) :
    view key (prior ++ [.record "archive.binding" (adopted key)] ++ later) =
      .record "archive.binding" key :: later := by
  rw [view_exact _ _ single, suffix_exact _ _ _ clean]

example : view "k" [.put 1 "past",.record "archive.binding" (adopted "k"),.put 2 "next"] =
    [.record "archive.binding" "k",.put 2 "next"] :=
  forward_only [.put 1 "past"] [.put 2 "next"] "k" (by simp [isBoundary])
    (by simp [RoundArchive.aligned, RoundArchive.bindings])

/-- M4, private retrospection: only the same adopted identity may select the
signed history for private thought. Not an epoch or a backfill source. -/
def prior (key : String) (es : List Entry) : Option (List Entry) :=
  if RoundArchive.aligned es (some (adopted key)) then
    some (es.takeWhile fun e => !isBoundary e)
  else none

theorem prior_bound (key : String) (es history : List Entry) (h : prior key es = some history) :
    RoundArchive.bindings es = [adopted key] ∧ history = es.takeWhile (fun e => !isBoundary e) := by
  unfold prior at h
  split at h
  · rename_i valid
    exact ⟨RoundArchive.aligned_exact _ _ valid, (Option.some.inj h).symm⟩
  · contradiction

example : prior "k" [.put 1 "past",.record "archive.binding" (adopted "k"),.put 2 "next"] =
    some [.put 1 "past"] := by simp [prior,RoundArchive.aligned,RoundArchive.bindings,isBoundary]
example : prior "k" [.put 1 "past"] = none := by simp [prior,RoundArchive.aligned,RoundArchive.bindings]

/-- Never trim the model context. Only the archive reader and its alignment
check use this projection. No grant means no change to the reader. -/
def project (w : Option MemoryWiring.Wiring) (profile : Option String) : List Entry → List Entry :=
  match w, RoundArchive.grant w profile with
  | some x, .ok (some g) => view (RoundArchive.scopeKey g x)
  | _, _ => id

/-- Not a repair operation. Unsigned, torn, stale or incompletely signed input
is never handed to the recovering writer. -/
def pinned (expected : String) (r : VbmJournal.Read) (v : VbmJournal.Verdict) : Bool :=
  !expected.isEmpty && r.head == expected.toUTF8.toList && r.tail.isEmpty &&
    JournalDrive.verdictView v == some (r.entries.length, 0)

theorem pinned_exact (s : String) (r : VbmJournal.Read) (v : VbmJournal.Verdict)
    (h : pinned s r v = true) : r.head = s.toUTF8.toList ∧ r.tail = [] ∧
      JournalDrive.verdictView v = some (r.entries.length, 0) := by
  simp [pinned] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

example : pinned "h" ⟨[],"h".toUTF8.toList,[]⟩ (.signed 0 0) = true := by simp [pinned, JournalDrive.verdictView]

/-- Only migrate at an answered chat boundary. No unfinished intent can follow
the new grant across recovery. No grant for retaining old notes is implied. -/
def ready (es : List Entry) : Bool :=
  RoundArchive.aligned es none && Session.phase es == .roundEnded &&
  !ChatTrace.retiredAccess es.toArray && (MemoryRetain.pendingDocWrites es).isEmpty &&
  (MemoryRetain.pendingNotes es).isEmpty &&
  (let events := ChatTrace.events es
   match events.getLast?, (RoundArchive.rounds events).getLast? with
   | some ⟨_,turn,.turnEnd .answered _⟩, some r => turn == r.seq + 1
   | _,_ => false)

def plan (expected : String) (w : MemoryWiring.Wiring) (profile : Option String)
    (r : VbmJournal.Read) (v : VbmJournal.Verdict) : Option Entry := do
  guard (pinned expected r v && (VbmJournal.openCalls r.entries).isEmpty)
  let some g ← (RoundArchive.grant (some w) profile).toOption | none
  guard (g.session == "forward-" ++ expected && w.stories.isSome && w.config.writeBank.isNone)
  let es ← (JournalDrive.decodeFrom 1 r.entries).toOption
  guard (ready es)
  return .record "archive.binding" (adopted (RoundArchive.scopeKey g w))

/-- Only a trusted, signed operator action can request a binding. This program
has no model, memory or message delivery port. Recheck the head under the fence. -/
def bindM {m : Type → Type} [Monad m] (expected : String) (w : Option MemoryWiring.Wiring)
    (profile : Option String) (inspect : m (VbmJournal.Read × VbmJournal.Verdict))
    (appendAt : String → Entry → m Bool) : m Bool := do
  let some x := w | return false
  let (r,v) ← inspect
  let some marker := plan expected x profile r v | return false
  appendAt expected marker

end LungSpec.ArchiveHandoff
