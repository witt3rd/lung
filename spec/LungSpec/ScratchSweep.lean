import LeanJson.Compat
import Std.Time
import LungSpec.Reattach
import LungSpec.ServeRun
/-! # LungSpec.ScratchSweep: grace-gated cleanup of stale scratch clones and directories (I-19)

Worker runs and gate scripts create scratch directories under the host profile's `tmp` root
(`lung-run.*`, `lung-tier1.*`, `lung-instr-*`, `lung-ledger-*`, `trust-keys.*`, `tier1-clean.*`,
`tmp.*`). When a run is interrupted or a script exits abnormally, those directories accumulate on
disk. This module specifies the pure, fail-closed sweep plan over that scratch root:

* **Profile configuration** (`tmpOfProfile`, `scratchGraceOfProfile`): reads `tmp` and
  `scratch_grace_s` from the host profile JSON. There is NO default grace number (`docs/limits.md`):
  without `scratch_grace_s` the sweep is OFF and emits a typed `refusal`; without `tmp` there is
  no scratch root to sweep and it is silently off. `wantsList` returns `some ()` only when both
  are present.
* **Fail-closed eligibility** (`eligible`): a candidate entry directly under `tmp` is removed ONLY
  when all of the following hold:
  1. `safeName`: non-empty, not `.` or `..`, and contains no `/` (never escapes the scratch root);
  2. `ours`: matches one of the known scratch prefixes (`scratchPrefixes`);
  3. `isDir` and `!isSymlink`: a real directory, never a symlink or regular file;
  4. `!hasActivePid`: no active process is associated with it;
  5. `!isClaimed`: not claimed by any live run record's `scratch` path;
  6. `mtime = some t` with `grace < now - t`: has a readable modification time strictly older
     than the grace (unreadable `mtime` is kept).
* **Soundness, completeness, and safety**: `plan_removes_iff` characterizes the exact set of
  removed paths; `plan_never_claimed`, `eligible_symlink_kept`, `eligible_non_dir_kept`,
  `eligible_active_pid_kept`, `eligible_young_kept`, `eligible_unaged_kept`,
  `eligible_foreign_kept`, `eligible_unsafe_kept`, `plan_off_without_grace`,
  `plan_off_without_root`, `plan_nodup`, `entries_removes`, and `entries_off_no_remove` prove the
  invariants, each beside a non-vacuity witness.

Unwired (`impl/` does not import this module yet; wiring follows in the port/wiring commits per
decision 0081). -/
namespace LungSpec.ScratchSweep
open LeanJson.Compat

/-- Read the host profile's `tmp` root (`none` when absent, not a string, or empty). -/
def tmpOfProfile (prof : Json) : Option String :=
  match (prof.getObjVal? "tmp").toOption.bind (·.getStr?.toOption) with
  | some "" => none
  | r => r

/-- Read the host profile's `scratch_grace_s` in seconds (`none` when absent or not a natural number;
there is no default). -/
def scratchGraceOfProfile (prof : Json) : Option Nat :=
  (prof.getObjVal? "scratch_grace_s").toOption.bind (·.getNat?.toOption)

theorem tmpOfProfile_empty : tmpOfProfile (Json.mkObj [("tmp", "")]) = none := by decide +kernel
theorem tmpOfProfile_some : tmpOfProfile (Json.mkObj [("tmp", "/var/tmp")]) = some "/var/tmp" := by decide +kernel
theorem scratchGraceOfProfile_none : scratchGraceOfProfile (Json.mkObj []) = none := by decide +kernel
theorem scratchGraceOfProfile_some : scratchGraceOfProfile (Json.mkObj [("scratch_grace_s", 3600)]) = some 3600 := by decide +kernel

/-- Known scratch directory prefixes created by lung workers, gates, and housekeeping scripts. -/
def scratchPrefixes : List String :=
  ["lung-", "trust-keys.", "tier1-clean.", "tmp."]

/-- Whether `name` is a safe single path component (non-empty, not `.` or `..`, no `/`). -/
def safeName (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." && !name.toList.contains '/'

/-- Whether `name` matches one of the known scratch prefixes. -/
def ours (name : String) : Bool :=
  scratchPrefixes.any fun p => p.toList.isPrefixOf name.toList

/-- Full path of a candidate entry under `root`. -/
def entryPath (root name : String) : String :=
  root ++ "/" ++ name

/-- One observed entry directly under the host profile's `tmp` root. -/
structure Candidate where
  /-- Basename of the entry under `tmp`. -/
  name : String
  /-- Whether the entry is a directory. -/
  isDir : Bool
  /-- Whether the entry is a symbolic link (always kept). -/
  isSymlink : Bool
  /-- Whether an active process / PID is associated with this entry (always kept). -/
  hasActivePid : Bool
  /-- Modification time in seconds since the epoch (`none` when unreadable; always kept). -/
  mtime : Option Nat
  deriving Repr, DecidableEq

/-- Whether a candidate is claimed by a live run record (matching either full path or basename). -/
def isClaimed (root : String) (claimed : List String) (c : Candidate) : Bool :=
  claimed.contains (entryPath root c.name) || claimed.contains c.name

/-- Fail-closed eligibility: `true` iff `c` is a safe-named, matching, non-symlink directory with
no active PID, not claimed by any live run record, and with a readable `mtime` older than `grace`. -/
def eligible (root : String) (grace now : Nat) (claimed : List String) (c : Candidate) : Bool :=
  safeName c.name && ours c.name && c.isDir && !c.isSymlink && !c.hasActivePid &&
    !isClaimed root claimed c &&
    (match c.mtime with | some t => decide (grace < now - t) | none => false)

/-- Fail-closed directory listing gate: if reading the directory failed (`ok = false`),
yields no candidates so nothing is removed. -/
def listCandidates (ok : Bool) (candidates : List Candidate) : List Candidate :=
  if ok then candidates else []

theorem listCandidates_failed (candidates : List Candidate) :
    listCandidates false candidates = [] := rfl

/-- The sweep plan: either `off` (with an optional refusal message) or `remove` with the list of
full paths to delete. -/
inductive Sweep
  | off (why : Option String)
  | remove (paths : List String)
  deriving Repr, DecidableEq

/-- Typed refusal emitted when `tmp` is configured but `scratch_grace_s` is absent. -/
def refusal : String :=
  "sweep of stale scratch directories is off: the host profile has no `scratch_grace_s`"

/-- Whether the `tmp` directory should be listed at all: only when both `tmp` and
`scratch_grace_s` are configured. -/
def wantsList (root : Option String) (grace : Option Nat) : Option Unit :=
  if root.isSome && grace.isSome then some () else none

theorem wantsList_iff (root : Option String) (grace : Option Nat) :
    wantsList root grace = some () ↔ root.isSome ∧ grace.isSome := by
  unfold wantsList
  by_cases h : (root.isSome && grace.isSome) = true <;> simp_all

theorem wantsList_witness :
    wantsList (some "/var/tmp") (some 3600) = some () ∧
    wantsList (some "/var/tmp") none = none ∧
    wantsList none (some 3600) = none := by decide

/-- **The sweep plan**: pure function of the profile's `tmp` root, `scratch_grace_s`, current
clock `now`, claimed scratch paths, and observed candidates. -/
def plan (root : Option String) (grace : Option Nat) (now : Nat)
    (claimed : List String) (candidates : List Candidate) : Sweep :=
  match root, grace with
  | some r, some g => .remove ((candidates.filter (eligible r g now claimed)).map (fun c => entryPath r c.name))
  | some _, none => .off (some refusal)
  | none, _ => .off none

/-- **Soundness and completeness**: a path is in the removal plan iff some candidate in `candidates`
maps to that path and satisfies `eligible`. -/
theorem plan_removes_iff (r : String) (g now : Nat) (claimed : List String)
    (candidates : List Candidate) (p : String) :
    p ∈ (match plan (some r) (some g) now claimed candidates with | .remove ps => ps | .off _ => []) ↔
      ∃ c ∈ candidates, entryPath r c.name = p ∧ eligible r g now claimed c = true := by
  simp [plan, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨hc, he⟩, rfl⟩; exact ⟨c, hc, rfl, he⟩
  · rintro ⟨c, hc, rfl, he⟩; exact ⟨c, ⟨hc, he⟩, rfl⟩

/-- Sample candidates for non-vacuity witnesses. -/
def staleDir : Candidate :=
  { name := "lung-run.abc123", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 }
def youngDir : Candidate :=
  { staleDir with name := "lung-tier1.xyz", mtime := some 990 }
def symlinkEntry : Candidate :=
  { staleDir with name := "lung-instr-1", isSymlink := true }
def nonDirEntry : Candidate :=
  { staleDir with name := "trust-keys.1", isDir := false }
def activePidDir : Candidate :=
  { staleDir with name := "lung-ledger-1", hasActivePid := true }
def unagedDir : Candidate :=
  { staleDir with name := "tier1-clean.1", mtime := none }
def foreignDir : Candidate :=
  { staleDir with name := "systemd-private-123" }
def unsafeDir : Candidate :=
  { staleDir with name := "../lung-run.bad" }

/-- **A claimed scratch directory is never removed**, whatever its age. -/
theorem plan_never_claimed (r : String) (g now : Nat) (claimed : List String)
    (candidates : List Candidate) (p : String) (h : p ∈ claimed) :
    p ∉ (match plan (some r) (some g) now claimed candidates with | .remove ps => ps | .off _ => []) := by
  intro hm
  obtain ⟨c, _, hp, he⟩ := (plan_removes_iff r g now claimed candidates p).1 hm
  subst hp
  simp [eligible, isClaimed, h] at he

theorem plan_claimed_witness :
    plan (some "/var/tmp") (some 60) 1000 ["/var/tmp/lung-run.abc123"] [staleDir] = .remove [] ∧
    plan (some "/var/tmp") (some 60) 1000 [] [staleDir] = .remove ["/var/tmp/lung-run.abc123"] := by decide +kernel

/-- **A symlink is never removed.** -/
theorem eligible_symlink_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : c.isSymlink = true) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_symlink_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [symlinkEntry] = .remove [] := by decide +kernel

/-- **A non-directory entry is never removed.** -/
theorem eligible_non_dir_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : c.isDir = false) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_non_dir_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [nonDirEntry] = .remove [] := by decide +kernel

/-- **A directory with an active PID is never removed.** -/
theorem eligible_active_pid_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : c.hasActivePid = true) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_active_pid_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [activePidDir] = .remove [] := by decide +kernel

/-- **A young directory is kept**: one modified within `grace` seconds is not removed. -/
theorem eligible_young_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (t : Nat) (h : c.mtime = some t) (hy : now - t ≤ g) :
    eligible r g now claimed c = false := by
  simp [eligible, h, Nat.not_lt.2 hy]

theorem eligible_young_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [youngDir] = .remove [] := by decide +kernel

/-- **An entry with no readable `mtime` is kept.** -/
theorem eligible_unaged_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : c.mtime = none) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_unaged_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [unagedDir] = .remove [] := by decide +kernel

/-- **A non-matching path is kept.** -/
theorem eligible_foreign_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : ours c.name = false) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_foreign_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [foreignDir] = .remove [] := by decide +kernel

/-- **A disallowed name (e.g. `..` or containing `/`) is kept.** -/
theorem eligible_unsafe_kept (r : String) (g now : Nat) (claimed : List String) (c : Candidate)
    (h : safeName c.name = false) : eligible r g now claimed c = false := by
  simp [eligible, h]

theorem eligible_unsafe_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [unsafeDir] = .remove [] := by decide +kernel

/-- **Without `scratch_grace_s`, the sweep is off and emits the typed refusal.** -/
theorem plan_off_without_grace (r : String) (now : Nat) (claimed : List String)
    (candidates : List Candidate) :
    plan (some r) none now claimed candidates = .off (some refusal) := rfl

/-- **Without `tmp`, there is no scratch root to sweep: off, and silent.** -/
theorem plan_off_without_root (g : Option Nat) (now : Nat) (claimed : List String)
    (candidates : List Candidate) :
    plan none g now claimed candidates = .off none := rfl

theorem plan_off_witness :
    plan (some "/var/tmp") none 1000 [] [staleDir] = .off (some refusal) ∧
    plan none (some 60) 1000 [] [staleDir] = .off none := ⟨rfl, rfl⟩

private theorem entryPath_inj (r : String) {a b : String} (h : entryPath r a = entryPath r b) : a = b := by
  unfold entryPath at h
  have h1 : (r ++ "/") ++ a = (r ++ "/") ++ b := by simpa [String.append_assoc] using h
  have h2 : (r ++ "/").toList ++ a.toList = (r ++ "/").toList ++ b.toList := by
    simpa [String.toList_append] using congrArg String.toList h1
  exact String.ext_iff.mpr (List.append_cancel_left h2)

/-- **Each path is removed at most once** when candidate basenames are distinct. -/
theorem plan_nodup (r : String) (g now : Nat) (claimed : List String)
    (candidates : List Candidate) (h : (candidates.map (·.name)).Nodup) :
    (match plan (some r) (some g) now claimed candidates with | .remove ps => ps | .off _ => []).Nodup := by
  simp only [plan]
  have hsub : ((candidates.filter (eligible r g now claimed)).map (·.name)).Nodup :=
    h.sublist (List.filter_sublist.map _)
  have hmap : (candidates.filter (eligible r g now claimed)).map (fun c => entryPath r c.name) =
      ((candidates.filter (eligible r g now claimed)).map (·.name)).map (entryPath r) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, List.Nodup, List.pairwise_map]
  exact hsub.imp (fun {a b} hne he => hne (entryPath_inj r he))

theorem plan_nodup_witness :
    plan (some "/var/tmp") (some 60) 1000 [] [staleDir, { staleDir with name := "tmp.xyz" }] =
      .remove ["/var/tmp/lung-run.abc123", "/var/tmp/tmp.xyz"] := by decide +kernel

/-- Log line emitted before removing a stale scratch directory. -/
def sweepLine (path : String) : String :=
  s!"sweep: scratch {path} is unclaimed and has outlived the grace: removing it"

/-- One action for the interpreter to perform: an optional log line and an optional path to remove. -/
structure Entry where
  say : Option String
  remove : Option String
  deriving Repr, DecidableEq

/-- Observed file-type classification of an entry under `tmp`, from `symlinkMetadata`. -/
inductive EntryKind
  | dir
  | symlink
  | other
  deriving Repr, DecidableEq

/-- Whether `entryHasActivePid` should be probed for an entry with metadata `meta?`: only when
it is a real directory. -/
def needsActivePidProbe (meta? : Option (EntryKind × Int)) : Bool :=
  match meta? with
  | some (.dir, _) => true
  | _ => false

theorem needsActivePidProbe_dir (modSec : Int) :
    needsActivePidProbe (some (.dir, modSec)) = true := rfl

theorem needsActivePidProbe_non_dir :
    needsActivePidProbe none = false ∧
    needsActivePidProbe (some (.symlink, 0)) = false ∧
    needsActivePidProbe (some (.other, 0)) = false := ⟨rfl, rfl, rfl⟩

/-- Construct a `Candidate` purely from its observed basename, metadata classification, active-PID
probe action, and raw modification timestamp in seconds (negative or `none` becomes `none`, failing closed). -/
def readCandidateWith {m : Type → Type} [Monad m] (name : String)
    (meta? : Option (EntryKind × Int)) (probeActivePid : m Bool) : m Candidate := do
  let hasActivePid ← if needsActivePidProbe meta? then probeActivePid else pure false
  match meta? with
  | none =>
    pure { name, isDir := false, isSymlink := false, hasActivePid := false, mtime := none }
  | some (kind, modSec) =>
    let isDir := kind == .dir
    let isSymlink := kind == .symlink
    let mtime := if modSec >= 0 then some modSec.toNat else none
    pure { name, isDir, isSymlink, hasActivePid := isDir && !isSymlink && hasActivePid, mtime }

/-- Pure specialization of `readCandidateWith` over an already-observed `hasActivePid` boolean. -/
def candidateOfMeta (name : String) (meta? : Option (EntryKind × Int)) (hasActivePid : Bool) :
    Candidate :=
  readCandidateWith (m := Id) name meta? (pure hasActivePid)

theorem candidateOfMeta_none (name : String) (active : Bool) :
    candidateOfMeta name none active =
      { name, isDir := false, isSymlink := false, hasActivePid := false, mtime := none } := rfl

theorem candidateOfMeta_symlink (name : String) (modSec : Int) (active : Bool) :
    (candidateOfMeta name (some (.symlink, modSec)) active).isSymlink = true := rfl

theorem candidateOfMeta_neg_mtime (name : String) (kind : EntryKind) (active : Bool) :
    (candidateOfMeta name (some (kind, -1)) active).mtime = none := by
  cases kind <;> rfl

theorem candidateOfMeta_witness :
    candidateOfMeta "lung-run.1" (some (.dir, 100)) false =
      { name := "lung-run.1", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 } ∧
    candidateOfMeta "lung-run.1" none true =
      { name := "lung-run.1", isDir := false, isSymlink := false, hasActivePid := false, mtime := none } ∧
    candidateOfMeta "lung-run.1" (some (.symlink, 100)) true =
      { name := "lung-run.1", isDir := false, isSymlink := true, hasActivePid := false, mtime := some 100 } := by
  decide

/-- Run an action when both `tmp` and `scratch_grace_s` are configured, returning `none` otherwise. -/
def withSweepRoot {m : Type → Type} [Monad m] (root : Option String) (grace : Option Nat)
    (k : String → m (List String × Option (List Candidate))) :
    m (List String × Option (List Candidate)) :=
  match wantsList root grace, root with
  | some (), some r => k r
  | _, _ => pure ([], none)

theorem withSweepRoot_off_no_grace (r : String) (k : String → Id (List String × Option (List Candidate))) :
    withSweepRoot (some r) none k = ([], none) := rfl

theorem withSweepRoot_off_no_root (g : Option Nat) (k : String → Id (List String × Option (List Candidate))) :
    withSweepRoot none g k = ([], none) := rfl

theorem withSweepRoot_witness :
    withSweepRoot (m := Id) (some "/var/tmp") none (fun _ => pure (["x"], some [])) = ([], none) ∧
    withSweepRoot (m := Id) (some "/var/tmp") (some 60) (fun r => pure ([r], some [])) = (["/var/tmp"], some []) :=
  ⟨rfl, rfl⟩

/-- **Interpreter entries**: log the refusal once when off, or log then remove each selected path. -/
def entries (root : Option String) (grace : Option Nat) (now : Nat)
    (claimed : List String) (candidates : Option (List Candidate)) : List Entry :=
  match plan root grace now claimed (candidates.getD []) with
  | .off why => why.toList.map fun w => { say := some w, remove := none }
  | .remove ps => ps.map fun p => { say := some (sweepLine p), remove := some p }

/-- The paths removed by `entries` match `plan`. -/
theorem entries_removes (r : String) (g now : Nat) (claimed : List String)
    (candidates : List Candidate) :
    (entries (some r) (some g) now claimed (some candidates)).filterMap (·.remove) =
      (candidates.filter (eligible r g now claimed)).map (fun c => entryPath r c.name) := by
  simp [entries, plan, List.filterMap_map, Function.comp_def]

/-- **A sweep without `scratch_grace_s` removes nothing.** -/
theorem entries_off_no_remove (root : Option String) (now : Nat) (claimed : List String)
    (candidates : Option (List Candidate)) (e : Entry)
    (h : e ∈ entries root none now claimed candidates) : e.remove = none := by
  cases root <;> simp [entries, plan] at h <;> (try subst h) <;> rfl

/-- **A sweep without `tmp` produces no entries.** -/
theorem entries_no_root_empty (grace : Option Nat) (now : Nat) (claimed : List String)
    (candidates : Option (List Candidate)) :
    entries none grace now claimed candidates = [] := by
  simp [entries, plan]

theorem entries_witness :
    entries (some "/var/tmp") (some 60) 1000 [] (some [staleDir, youngDir]) =
      [{ say := some (sweepLine "/var/tmp/lung-run.abc123"), remove := some "/var/tmp/lung-run.abc123" }] ∧
    entries (some "/var/tmp") none 1000 [] none = [{ say := some refusal, remove := none }] ∧
    entries none (some 60) 1000 [] none = [] := by decide +kernel


/-- Trim ASCII whitespace from an optional file text, returning `none` when missing or blank. -/
def trimNonEmpty (s : Option String) : Option String :=
  s.bind fun raw =>
    let t := raw.trimAscii.toString
    if t.isEmpty then none else some t

theorem trimNonEmpty_none : trimNonEmpty none = none := rfl

theorem trimNonEmpty_empty (raw : String) (h : raw.trimAscii.isEmpty = true) :
    trimNonEmpty (some raw) = none := by
  simp [trimNonEmpty, h]

theorem trimNonEmpty_nonempty (raw : String) (h : raw.trimAscii.isEmpty = false) :
    trimNonEmpty (some raw) = some raw.trimAscii.toString := by
  simp [trimNonEmpty, h]

#guard trimNonEmpty (some "  \n\t ") == none
#guard trimNonEmpty (some " /var/tmp/lung-run.1 \n") == some "/var/tmp/lung-run.1"

/-- Whether `/proc/<pid>/stat` text indicates an active (present, non-zombie) process. -/
def pidActiveOfStat (txt : Option String) : Bool :=
  match txt with
  | none => false
  | some s =>
    match LungSpec.Reattach.statOf s with
    | some p => p.state != 'Z'
    | none => true

theorem pidActiveOfStat_none : pidActiveOfStat none = false := rfl
theorem pidActiveOfStat_zombie :
    pidActiveOfStat (some (LungSpec.Reattach.statText "sleep" 'Z' 1)) = false := by decide
theorem pidActiveOfStat_alive :
    pidActiveOfStat (some (LungSpec.Reattach.statText "sleep" 'S' 1)) = true := by decide
theorem pidActiveOfStat_unparsed : pidActiveOfStat (some "unparsed") = true := by decide

/-- Map `IO.FS.FileType` to `EntryKind` (non-directory, non-symlink entries become `.other`). -/
def entryKindOfFileType (t : IO.FS.FileType) : EntryKind :=
  match t with
  | .dir => .dir
  | .symlink => .symlink
  | _ => .other

/-- Project optional `symlinkMetadata` into `(EntryKind, modSec)` for `readCandidateWith`. -/
def metaOfMetadata (mdOpt : Option IO.FS.Metadata) : Option (EntryKind × Int) :=
  mdOpt.map fun md => (entryKindOfFileType md.type, md.modified.sec)

theorem entryKindOfFileType_cases :
    entryKindOfFileType .dir = .dir ∧
    entryKindOfFileType .symlink = .symlink ∧
    entryKindOfFileType .file = .other ∧
    entryKindOfFileType .other = .other := ⟨rfl, rfl, rfl, rfl⟩

theorem metaOfMetadata_none : metaOfMetadata none = none := rfl
theorem metaOfMetadata_some (md : IO.FS.Metadata) :
    metaOfMetadata (some md) = some (entryKindOfFileType md.type, md.modified.sec) := rfl

/-- Sort directory entries deterministically by `fileName`. -/
def sortDirEntries (xs : Array IO.FS.DirEntry) : List IO.FS.DirEntry :=
  (xs.qsort (·.fileName < ·.fileName)).toList

theorem sortDirEntries_empty : sortDirEntries #[] = [] := rfl

/-- Read and sort subdirectory paths under `dir`, returning `none` when reading fails. -/
def readSubdirsM {m : Type → Type} [Monad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry)))
    (dir : String) : m (Option (List String)) := do
  match ← readDir dir with
  | none => pure none
  | some entries => pure (some ((sortDirEntries entries).map (·.path.toString)))

theorem readSubdirsM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry))) (dir : String)
    (h : readDir dir = pure none) :
    readSubdirsM readDir dir = pure none := by
  simp [readSubdirsM, h]

theorem readSubdirsM_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry))) (dir : String)
    (entries : Array IO.FS.DirEntry) (h : readDir dir = pure (some entries)) :
    readSubdirsM readDir dir = pure (some ((sortDirEntries entries).map (·.path.toString))) := by
  simp [readSubdirsM, h]

theorem readSubdirsM_witness :
    Id.run (readSubdirsM (m := Id) (fun _ => none) "/h/.lung/runs") = none ∧
    Id.run (readSubdirsM (m := Id) (fun _ => some #[]) "/h/.lung/runs") = some [] := by
  decide

/-- Path to the `scratch` file inside a run record directory. -/
def scratchFilePath (runDir : String) : String := s!"{runDir}/scratch"

/-- Candidate PID files inside a scratch directory. -/
def entryPidPaths (root name : String) : List String :=
  let full := entryPath root name
  [s!"{full}/pid", s!"{full}/worker.pid"]

/-- Whether a scratch entry is associated with an active PID path from run records. -/
def hasActivePidPath (root name : String) (activePidPaths : List String) : Bool :=
  activePidPaths.contains (entryPath root name) || activePidPaths.contains name

/-- Accumulate a run record's `scratch` path into `(claimed, activePidPaths)`. -/
def recordClaimStep (acc : List String × List String) (scratch? : Option String) (active : Bool) :
    List String × List String :=
  match scratch? with
  | none => acc
  | some p => (acc.1 ++ [p], if active then acc.2 ++ [p] else acc.2)

theorem scratchFilePath_eq (d : String) : scratchFilePath d = s!"{d}/scratch" := rfl
theorem entryPidPaths_eq (root name : String) :
    entryPidPaths root name = [s!"{entryPath root name}/pid", s!"{entryPath root name}/worker.pid"] := rfl

theorem hasActivePidPath_witness :
    hasActivePidPath "/var/tmp" "lung-run.1" ["/var/tmp/lung-run.1"] = true ∧
    hasActivePidPath "/var/tmp" "lung-run.1" ["lung-run.1"] = true ∧
    hasActivePidPath "/var/tmp" "lung-run.1" ["/var/tmp/other"] = false := by decide

theorem recordClaimStep_witness :
    recordClaimStep ([], []) none true = ([], []) ∧
    recordClaimStep ([], []) (some "/var/tmp/a") false = (["/var/tmp/a"], []) ∧
    recordClaimStep (["/var/tmp/a"], []) (some "/var/tmp/b") true =
      (["/var/tmp/a", "/var/tmp/b"], ["/var/tmp/b"]) := by decide

/-- Result of executing a scratch sweep. -/
structure SweepResult where
  said : List String := []
  removed : List String := []
  failed : List (String × String) := []
  deriving Repr, DecidableEq

/-- Pure state transition for one `Entry` execution in `SweepResult`. -/
def stepSweepResult (acc : SweepResult) (said? : Option String)
    (removeOutcome? : Option (String × Except String Unit)) : SweepResult :=
  let said := match said? with
    | some msg => acc.said ++ [msg]
    | none => acc.said
  let (removed, failed) := match removeOutcome? with
    | some (path, .ok ()) => (acc.removed ++ [path], acc.failed)
    | some (path, .error err) => (acc.removed, acc.failed ++ [(path, err)])
    | none => (acc.removed, acc.failed)
  { said, removed, failed }

theorem stepSweepResult_ok (acc : SweepResult) (said? : Option String) (path : String) :
    (stepSweepResult acc said? (some (path, .ok ()))).removed = acc.removed ++ [path] ∧
    (stepSweepResult acc said? (some (path, .ok ()))).failed = acc.failed := ⟨rfl, rfl⟩

theorem stepSweepResult_err (acc : SweepResult) (said? : Option String) (path err : String) :
    (stepSweepResult acc said? (some (path, .error err))).removed = acc.removed ∧
    (stepSweepResult acc said? (some (path, .error err))).failed = acc.failed ++ [(path, err)] :=
  ⟨rfl, rfl⟩

theorem stepSweepResult_witness :
    stepSweepResult {} (some "hi") (some ("/var/tmp/a", .ok ())) =
      { said := ["hi"], removed := ["/var/tmp/a"], failed := [] } ∧
    stepSweepResult { said := ["hi"], removed := ["/var/tmp/a"], failed := [] }
      (some "bye") (some ("/var/tmp/b", .error "boom")) =
      { said := ["hi", "bye"], removed := ["/var/tmp/a"], failed := [("/var/tmp/b", "boom")] } := by
  decide


/-- Candidate PID files inside a run record directory. -/
def recordPidPaths (runDir : String) : List String :=
  [LungSpec.ServeRun.pidPath runDir, LungSpec.ServeRun.workerPidPath runDir]

theorem recordPidPaths_eq (d : String) :
    recordPidPaths d = [LungSpec.ServeRun.pidPath d, LungSpec.ServeRun.workerPidPath d] := rfl

/-- Probe a list of PID files in order, returning `true` on the first active PID. -/
def hasAnyActivePid {m : Type → Type} [Monad m] (pidFiles : List String)
    (readFile : String → m (Option String)) (pidActive : Nat → m Bool) : m Bool :=
  match pidFiles with
  | [] => pure false
  | pidFile :: rest => do
    match LungSpec.ServeRun.natOfFile (← readFile pidFile) with
    | some pid => if ← pidActive pid then pure true else hasAnyActivePid rest readFile pidActive
    | none => hasAnyActivePid rest readFile pidActive

theorem hasAnyActivePid_nil {m : Type → Type} [Monad m]
    (readFile : String → m (Option String)) (pidActive : Nat → m Bool) :
    hasAnyActivePid [] readFile pidActive = pure false := rfl

#guard Id.run (hasAnyActivePid (m := Id) ["/a/pid", "/a/worker.pid"]
  (fun p => pure (if p == "/a/worker.pid" then some "42" else none)) (fun pid => pure (pid == 42))) == true
#guard Id.run (hasAnyActivePid (m := Id) ["/a/pid"] (fun _ => pure (some "42")) (fun _ => pure false)) == false

/-- Whether a candidate entry under `root` has an active PID either via `activePidPaths`
or via its own `pid` / `worker.pid` files. -/
def entryHasActivePidWith {m : Type → Type} [Monad m] (root name : String)
    (activePidPaths : List String) (readFile : String → m (Option String))
    (pidActive : Nat → m Bool) : m Bool := do
  if hasActivePidPath root name activePidPaths then return true
  hasAnyActivePid (entryPidPaths root name) readFile pidActive

theorem entryHasActivePidWith_claimed_path {m : Type → Type} [Monad m] [LawfulMonad m]
    (root name : String) (activePidPaths : List String)
    (readFile : String → m (Option String)) (pidActive : Nat → m Bool)
    (h : hasActivePidPath root name activePidPaths = true) :
    entryHasActivePidWith root name activePidPaths readFile pidActive = pure true := by
  simp [entryHasActivePidWith, h]

#guard Id.run (entryHasActivePidWith (m := Id) "/var/tmp" "lung-run.1" ["/var/tmp/lung-run.1"]
  (fun _ => pure none) (fun _ => pure false)) == true
#guard Id.run (entryHasActivePidWith (m := Id) "/var/tmp" "lung-run.1" []
  (fun p => pure (if p == "/var/tmp/lung-run.1/pid" then some "99" else none))
  (fun pid => pure (pid == 99))) == true
#guard Id.run (entryHasActivePidWith (m := Id) "/var/tmp" "lung-run.1" []
  (fun _ => pure none) (fun _ => pure false)) == false

/-- Read one directory entry into a `Candidate` using injected `symlinkMetadata`, `readFile`, and
`pidActive` ports, failing closed when metadata is unreadable. -/
def readCandidateM {m : Type → Type} [Monad m]
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) : m Candidate := do
  let name := e.fileName
  let mdOpt ← symlinkMetadata e.path
  readCandidateWith name (metaOfMetadata mdOpt)
    (entryHasActivePidWith root name activePidPaths readFile pidActive)

theorem readCandidateM_no_meta {m : Type → Type} [Monad m] [LawfulMonad m]
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry)
    (hmd : symlinkMetadata e.path = pure none) :
    readCandidateM symlinkMetadata readFile pidActive root activePidPaths e =
      pure { name := e.fileName, isDir := false, isSymlink := false, hasActivePid := false, mtime := none } := by
  simp [readCandidateM, hmd, metaOfMetadata, readCandidateWith, needsActivePidProbe]

theorem readCandidateM_symlink {m : Type → Type} [Monad m] [LawfulMonad m]
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry)
    (md : IO.FS.Metadata) (hmd : symlinkMetadata e.path = pure (some md))
    (hsym : md.type = .symlink) :
    readCandidateM symlinkMetadata readFile pidActive root activePidPaths e =
      pure { name := e.fileName, isDir := false, isSymlink := true, hasActivePid := false,
             mtime := if md.modified.sec >= 0 then some md.modified.sec.toNat else none } := by
  simp [readCandidateM, hmd, metaOfMetadata, entryKindOfFileType, hsym, readCandidateWith,
    needsActivePidProbe]
  rfl

theorem readCandidateM_witness :
    Id.run (readCandidateM (m := Id) (fun _ => none) (fun _ => none) (fun _ => false)
      "/var/tmp" [] (IO.FS.DirEntry.mk ⟨"/var/tmp"⟩ "lung-run.1")) =
      { name := "lung-run.1", isDir := false, isSymlink := false, hasActivePid := false, mtime := none } :=
  rfl

/-- List and inspect entries directly under `root` in deterministic filename order, returning `none`
when reading `root` fails (fail-closed: `entries` removes nothing on `none`). -/
def listCandidatesM {m : Type → Type} [Monad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry)))
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String) : m (Option (List Candidate)) := do
  match ← readDir root with
  | none => pure none
  | some entries =>
    let sorted := sortDirEntries entries
    let cs ← sorted.mapM (readCandidateM symlinkMetadata readFile pidActive root activePidPaths)
    pure (some cs)

theorem listCandidatesM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry)))
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String)
    (h : readDir root = pure none) :
    listCandidatesM readDir symlinkMetadata readFile pidActive root activePidPaths = pure none := by
  simp [listCandidatesM, h]

theorem listCandidatesM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : String → m (Option (Array IO.FS.DirEntry)))
    (symlinkMetadata : System.FilePath → m (Option IO.FS.Metadata))
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (root : String) (activePidPaths : List String)
    (h : readDir root = pure (some #[])) :
    listCandidatesM readDir symlinkMetadata readFile pidActive root activePidPaths = pure (some []) := by
  have hsort : sortDirEntries #[] = [] := rfl
  simp [listCandidatesM, h, hsort]

theorem listCandidatesM_witness :
    Id.run (listCandidatesM (m := Id) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => false)
      "/var/tmp" []) = none ∧
    Id.run (listCandidatesM (m := Id) (fun _ => some #[]) (fun _ => none) (fun _ => none) (fun _ => false)
      "/var/tmp" []) = some [] := by
  decide


/-- Read and accumulate claimed `scratch` paths and active-PID scratch paths from `<home>/runs/`. -/
def readRunClaimsM {m : Type → Type} [Monad m]
    (runsExists : String → m Bool)
    (readRunDirs : String → m (Option (List String)))
    (isDir : String → m Bool)
    (readFile : String → m (Option String))
    (pidActive : Nat → m Bool)
    (home : String) : m (List String × List String) := do
  let dir := LungSpec.ServeRun.runsDir home
  let ex ← runsExists dir
  if !ex then
    pure ([], [])
  else
    match ← readRunDirs dir with
    | none => pure ([], [])
    | some runDirs =>
      runDirs.foldlM (fun acc d => do
        let dOk ← isDir d
        if !dOk then
          pure acc
        else
          let raw ← readFile (scratchFilePath d)
          let scratch? := trimNonEmpty raw
          let active ← match scratch? with
            | some _ => hasAnyActivePid (recordPidPaths d) readFile pidActive
            | none => pure false
          pure (recordClaimStep acc scratch? active)) ([], [])

theorem readRunClaimsM_no_runs_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (runsExists : String → m Bool) (readRunDirs : String → m (Option (List String)))
    (isDir : String → m Bool) (readFile : String → m (Option String))
    (pidActive : Nat → m Bool) (home : String)
    (h : runsExists (LungSpec.ServeRun.runsDir home) = pure false) :
    readRunClaimsM runsExists readRunDirs isDir readFile pidActive home = pure ([], []) := by
  simp [readRunClaimsM, h]

theorem readRunClaimsM_unreadable {m : Type → Type} [Monad m] [LawfulMonad m]
    (runsExists : String → m Bool) (readRunDirs : String → m (Option (List String)))
    (isDir : String → m Bool) (readFile : String → m (Option String))
    (pidActive : Nat → m Bool) (home : String)
    (hex : runsExists (LungSpec.ServeRun.runsDir home) = pure true)
    (hnone : readRunDirs (LungSpec.ServeRun.runsDir home) = pure none) :
    readRunClaimsM runsExists readRunDirs isDir readFile pidActive home = pure ([], []) := by
  simp [readRunClaimsM, hex, hnone]

theorem readRunClaimsM_skips_non_dir (d : String) (home : String)
    (readFile : String → Id (Option String)) (pidActive : Nat → Id Bool) :
    Id.run (readRunClaimsM (m := Id) (fun _ => true) (fun _ => some [d]) (fun _ => false)
      readFile pidActive home) = ([], []) := rfl

theorem readRunClaimsM_witness :
    Id.run (readRunClaimsM (m := Id) (fun _ => false) (fun _ => some ["/h/.lung/runs/r1"])
      (fun _ => true) (fun _ => some "/var/tmp/a") (fun _ => true) "/h/.lung") = ([], []) ∧
    Id.run (readRunClaimsM (m := Id) (fun _ => true) (fun _ => some ["/h/.lung/runs/r1"])
      (fun _ => true) (fun _ => none) (fun _ => false) "/h/.lung") = ([], []) := ⟨rfl, rfl⟩

#guard Id.run (readRunClaimsM (m := Id) (fun _ => true)
  (fun _ => some ["/h/.lung/runs/r1", "/h/.lung/runs/r2", "/h/.lung/runs/r3"])
  (fun d => d != "/h/.lung/runs/r1")
  (fun p =>
    if p == "/h/.lung/runs/r2/scratch" then some " /var/tmp/a 
"
    else if p == "/h/.lung/runs/r2/pid" then some "42"
    else if p == "/h/.lung/runs/r3/scratch" then some "/var/tmp/b"
    else if p == "/h/.lung/runs/r3/worker.pid" then some "43"
    else none)
  (fun pid => pid == 42) "/h/.lung") == (["/var/tmp/a", "/var/tmp/b"], ["/var/tmp/a"])

/-- Execute one `Entry`: emit its `say` line if present, remove its `remove` path if present, and
record the outcome in `SweepResult`. -/
def execSweepEntryM {m : Type → Type} [Monad m]
    (say : String → m Unit)
    (removeDir : String → m (Except String Unit))
    (acc : SweepResult) (en : Entry) : m SweepResult := do
  if let some msg := en.say then say msg
  let removeOutcome? ← match en.remove with
    | some path =>
      let res ← removeDir path
      pure (some (path, res))
    | none => pure none
  pure (stepSweepResult acc en.say removeOutcome?)

theorem execSweepEntryM_say_only {m : Type → Type} [Monad m] [LawfulMonad m]
    (say : String → m Unit) (removeDir : String → m (Except String Unit))
    (acc : SweepResult) (msg : String) :
    execSweepEntryM say removeDir acc { say := some msg, remove := none } =
      (do say msg; pure (stepSweepResult acc (some msg) none)) := by
  simp [execSweepEntryM]

theorem execSweepEntryM_remove_ok (acc : SweepResult) (msg path : String) :
    Id.run (execSweepEntryM (m := Id) (fun _ => ()) (fun _ => .ok ()) acc
      { say := some msg, remove := some path }) =
      { said := acc.said ++ [msg], removed := acc.removed ++ [path], failed := acc.failed } := rfl

theorem execSweepEntryM_remove_err (acc : SweepResult) (msg path err : String) :
    Id.run (execSweepEntryM (m := Id) (fun _ => ()) (fun _ => .error err) acc
      { say := some msg, remove := some path }) =
      { said := acc.said ++ [msg], removed := acc.removed, failed := acc.failed ++ [(path, err)] } := rfl

theorem execSweepEntryM_witness :
    Id.run (execSweepEntryM (m := Id) (fun _ => ()) (fun _ => .ok ()) {}
      { say := some (sweepLine "/var/tmp/lung-run.1"), remove := some "/var/tmp/lung-run.1" }) =
      { said := [sweepLine "/var/tmp/lung-run.1"], removed := ["/var/tmp/lung-run.1"], failed := [] } ∧
    Id.run (execSweepEntryM (m := Id) (fun _ => ()) (fun _ => .error "eperm") {}
      { say := some (sweepLine "/var/tmp/lung-run.2"), remove := some "/var/tmp/lung-run.2" }) =
      { said := [sweepLine "/var/tmp/lung-run.2"], removed := [], failed := [("/var/tmp/lung-run.2", "eperm")] } := by
  decide

/-- Orchestrate a full scratch sweep over `prof` and `home` using injected `readClaims`,
`listCandidates`, `clock`, `say`, and `removeDir` ports. -/
def sweepWithM {m : Type → Type} [Monad m]
    (readClaims : String → m (List String × List String))
    (listCandidates : String → List String → m (Option (List Candidate)))
    (clock : m Nat)
    (say : String → m Unit)
    (removeDir : String → m (Except String Unit))
    (prof : Json) (home : String) : m SweepResult := do
  let root := tmpOfProfile prof
  let grace := scratchGraceOfProfile prof
  let (claimed, candidates) ← withSweepRoot root grace fun r => do
    let (cl, activePidPaths) ← readClaims home
    let cs ← listCandidates r activePidPaths
    pure (cl, cs)
  let now ← clock
  (entries root grace now claimed candidates).foldlM (execSweepEntryM say removeDir) {}

theorem sweepWithM_no_root {m : Type → Type} [Monad m] [LawfulMonad m]
    (readClaims : String → m (List String × List String))
    (listCandidates : String → List String → m (Option (List Candidate)))
    (clock : m Nat) (say : String → m Unit) (removeDir : String → m (Except String Unit))
    (prof : Json) (home : String) (hroot : tmpOfProfile prof = none) :
    sweepWithM readClaims listCandidates clock say removeDir prof home = (do
      let _ ← clock
      pure {}) := by
  simp [sweepWithM, hroot, withSweepRoot, wantsList, entries, plan]

theorem sweepWithM_no_grace {m : Type → Type} [Monad m] [LawfulMonad m]
    (readClaims : String → m (List String × List String))
    (listCandidates : String → List String → m (Option (List Candidate)))
    (clock : m Nat) (say : String → m Unit) (removeDir : String → m (Except String Unit))
    (prof : Json) (home r : String)
    (hroot : tmpOfProfile prof = some r) (hgrace : scratchGraceOfProfile prof = none) :
    sweepWithM readClaims listCandidates clock say removeDir prof home = (do
      let _ ← clock
      say refusal
      pure { said := [refusal], removed := [], failed := [] }) := by
  simp [sweepWithM, hroot, hgrace, withSweepRoot, wantsList, entries, plan, execSweepEntryM,
    stepSweepResult]

theorem sweepWithM_list_failed {m : Type → Type} [Monad m] [LawfulMonad m]
    (readClaims : String → m (List String × List String))
    (listCandidates : String → List String → m (Option (List Candidate)))
    (clock : m Nat) (say : String → m Unit) (removeDir : String → m (Except String Unit))
    (prof : Json) (home r : String) (g : Nat)
    (cl active : List String)
    (hroot : tmpOfProfile prof = some r) (hgrace : scratchGraceOfProfile prof = some g)
    (hclaims : readClaims home = pure (cl, active))
    (hlist : listCandidates r active = pure none) :
    sweepWithM readClaims listCandidates clock say removeDir prof home = (do
      let _ ← clock
      pure {}) := by
  simp [sweepWithM, hroot, hgrace, withSweepRoot, wantsList, hclaims, hlist, entries, plan]

theorem sweepWithM_witness :
    Id.run (sweepWithM (m := Id) (fun _ => ([], [])) (fun _ _ => some [staleDir, youngDir]) 1000
      (fun _ => ()) (fun _ => .ok ()) (Json.mkObj []) "/h/.lung") = {} ∧
    Id.run (sweepWithM (m := Id) (fun _ => ([], [])) (fun _ _ => some [staleDir, youngDir]) 1000
      (fun _ => ()) (fun _ => .ok ()) (Json.mkObj [("tmp", "/var/tmp")]) "/h/.lung") =
      { said := [refusal], removed := [], failed := [] } ∧
    Id.run (sweepWithM (m := Id) (fun _ => ([], [])) (fun _ _ => some [staleDir, youngDir]) 1000
      (fun _ => ()) (fun _ => .ok ())
      (Json.mkObj [("tmp", "/var/tmp"), ("scratch_grace_s", 60)]) "/h/.lung") =
      { said := [sweepLine "/var/tmp/lung-run.abc123"],
        removed := ["/var/tmp/lung-run.abc123"],
        failed := [] } := by
  decide +kernel

/-- Read a file optionally, returning `none` if reading throws. -/
def readOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (p : String) : m (Option String) :=
  try pure (some (← readFile p)) catch _ => pure none

/-- Check whether `p` is a directory, returning `false` if probing throws. -/
def isDirM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (isDir : System.FilePath → m Bool) (p : String) : m Bool :=
  try isDir (System.FilePath.mk p) catch _ => pure false

/-- Read a directory's entries optionally, returning `none` if reading throws. -/
def readDirOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry)) (dir : String) :
    m (Option (Array IO.FS.DirEntry)) :=
  try pure (some (← readDir dir)) catch _ => pure none

/-- Read `symlinkMetadata` optionally, returning `none` if probing throws. -/
def symlinkMetadataOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata) (p : System.FilePath) :
    m (Option IO.FS.Metadata) :=
  try pure (some (← symlinkMetadata p)) catch _ => pure none

/-- Remove a directory recursively, returning `.ok ()` on success or `.error (toString e)` on throw. -/
def removeDirM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (removeDirAll : System.FilePath → m Unit) (path : String) : m (Except String Unit) :=
  try
    removeDirAll path
    pure (.ok ())
  catch e =>
    pure (.error (toString e))

theorem readOptM_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (p s : String) (h : readFile p = .ok s) :
    readOptM readFile p = .ok (some s) := by
  simp [readOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem readOptM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (p : String) (e : ε) (h : readFile p = .error e) :
    readOptM readFile p = .ok none := by
  simp [readOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem isDirM_ok {ε : Type} (isDir : System.FilePath → Except ε Bool)
    (p : String) (b : Bool) (h : isDir (System.FilePath.mk p) = .ok b) :
    isDirM isDir p = .ok b := by
  simp [isDirM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]

theorem isDirM_err {ε : Type} (isDir : System.FilePath → Except ε Bool)
    (p : String) (e : ε) (h : isDir (System.FilePath.mk p) = .error e) :
    isDirM isDir p = .ok false := by
  simp [isDirM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem readDirOptM_ok {ε : Type} (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (dir : String) (entries : Array IO.FS.DirEntry) (h : readDir dir = .ok entries) :
    readDirOptM readDir dir = .ok (some entries) := by
  simp [readDirOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem readDirOptM_err {ε : Type} (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (dir : String) (e : ε) (h : readDir dir = .error e) :
    readDirOptM readDir dir = .ok none := by
  simp [readDirOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem symlinkMetadataOptM_ok {ε : Type} (symlinkMetadata : System.FilePath → Except ε IO.FS.Metadata)
    (p : System.FilePath) (md : IO.FS.Metadata) (h : symlinkMetadata p = .ok md) :
    symlinkMetadataOptM symlinkMetadata p = .ok (some md) := by
  simp [symlinkMetadataOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem symlinkMetadataOptM_err {ε : Type} (symlinkMetadata : System.FilePath → Except ε IO.FS.Metadata)
    (p : System.FilePath) (e : ε) (h : symlinkMetadata p = .error e) :
    symlinkMetadataOptM symlinkMetadata p = .ok none := by
  simp [symlinkMetadataOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem removeDirM_ok {ε : Type} [ToString ε] (removeDirAll : System.FilePath → Except ε Unit)
    (path : String) (h : removeDirAll path = .ok ()) :
    removeDirM removeDirAll path = .ok (.ok ()) := by
  simp [removeDirM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem removeDirM_err {ε : Type} [ToString ε] (removeDirAll : System.FilePath → Except ε Unit)
    (path : String) (e : ε) (h : removeDirAll path = .error e) :
    removeDirM removeDirAll path = .ok (.error (toString e)) := by
  simp [removeDirM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem catchWrappers_witness :
    readOptM (fun _ => (Except.ok "42" : Except String String)) "/p" = .ok (some "42") ∧
    readOptM (fun _ => (Except.error "enoent" : Except String String)) "/p" = .ok none ∧
    isDirM (fun _ => (Except.ok true : Except String Bool)) "/p" = .ok true ∧
    isDirM (fun _ => (Except.error "eperm" : Except String Bool)) "/p" = .ok false ∧
    readDirOptM (fun _ => (Except.ok #[] : Except String (Array IO.FS.DirEntry))) "/d" = .ok (some #[]) ∧
    readDirOptM (fun _ => (Except.error "enoent" : Except String (Array IO.FS.DirEntry))) "/d" = .ok none ∧
    symlinkMetadataOptM (fun _ => (Except.error "enoent" : Except String IO.FS.Metadata)) ⟨"/p"⟩ = .ok none ∧
    removeDirM (fun _ => (Except.ok () : Except String Unit)) "/d" = .ok (.ok ()) ∧
    removeDirM (fun _ => (Except.error "ebusy" : Except String Unit)) "/d" = .ok (.error "ebusy") :=
  ⟨readOptM_ok _ "/p" "42" rfl,
   readOptM_err _ "/p" "enoent" rfl,
   isDirM_ok _ "/p" true rfl,
   isDirM_err _ "/p" "eperm" rfl,
   readDirOptM_ok _ "/d" #[] rfl,
   readDirOptM_err _ "/d" "enoent" rfl,
   symlinkMetadataOptM_err _ ⟨"/p"⟩ "enoent" rfl,
   removeDirM_ok _ "/d" rfl,
   removeDirM_err _ "/d" "ebusy" rfl⟩

/-- Read current epoch seconds from a `Std.Time.Timestamp` clock action `now`. -/
def nowSecondsM {m : Type → Type} [Functor m] (now : m Std.Time.Timestamp) : m Nat :=
  (fun t => t.toSecondsSinceUnixEpoch.val.toNat) <$> now

/-- Pure `Std.Time.Timestamp` to epoch seconds conversion. -/
theorem nowSecondsM_pure (t : Std.Time.Timestamp) :
    nowSecondsM (m := Id) t = t.toSecondsSinceUnixEpoch.val.toNat := rfl

theorem nowSecondsM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : m Std.Time.Timestamp) (t : Std.Time.Timestamp) (h : now = pure t) :
    nowSecondsM now = pure t.toSecondsSinceUnixEpoch.val.toNat := by
  simp [nowSecondsM, h]

/-- Lift a `base`-typed `pathExists` probe into `m` for a `String` path. -/
def pathExistsLiftM {m base : Type → Type} [Monad m] [MonadLiftT base m]
    (pathExists : System.FilePath → base Bool) (p : String) : m Bool :=
  liftM (pathExists (System.FilePath.mk p))

/-- Lift a `base`-typed `isDir` probe into `m` via `isDirM`, failing closed (`false`) on throw. -/
def isDirLiftM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (isDir : System.FilePath → base Bool) (p : String) : m Bool :=
  isDirM (fun fp => liftM (isDir fp)) p

theorem pathExistsLiftM_id (pathExists : System.FilePath → Id Bool) (p : String) :
    pathExistsLiftM (m := Id) pathExists p = pathExists (System.FilePath.mk p) := rfl

theorem isDirLiftM_except {ε : Type} (isDir : System.FilePath → Id Bool) (p : String) :
    isDirLiftM (m := Except ε) (ε := ε) isDir p = .ok (isDir (System.FilePath.mk p)) := by
  simp [isDirLiftM, isDirM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch]
  rfl

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`), failing closed (`false`) if unreadable. -/
def isPidActiveM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (pid : Nat) : m Bool := do
  pure (pidActiveOfStat (← readOptM readFile (LungSpec.ServeRun.procStatPath pid)))

theorem isPidActiveM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (pid : Nat) (e : ε) (h : readFile (LungSpec.ServeRun.procStatPath pid) = .error e) :
    isPidActiveM readFile pid = .ok false := by
  simp [isPidActiveM, readOptM_err readFile _ e h, pidActiveOfStat]
  rfl

theorem isPidActiveM_zombie {ε : Type} (readFile : System.FilePath → Except ε String)
    (pid : Nat) (h : readFile (LungSpec.ServeRun.procStatPath pid) = .ok (LungSpec.Reattach.statText "sleep" 'Z' 1)) :
    isPidActiveM readFile pid = .ok false := by
  simp [isPidActiveM, readOptM_ok readFile _ _ h]
  rfl

theorem isPidActiveM_alive {ε : Type} (readFile : System.FilePath → Except ε String)
    (pid : Nat) (h : readFile (LungSpec.ServeRun.procStatPath pid) = .ok (LungSpec.Reattach.statText "sleep" 'S' 1)) :
    isPidActiveM readFile pid = .ok true := by
  simp [isPidActiveM, readOptM_ok readFile _ _ h]
  rfl

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths
directly from raw filesystem ports. -/
def readRunClaimsPortM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (home : String) : m (List String × List String) :=
  readRunClaimsM (pathExistsLiftM pathExists) (readSubdirsM (readDirOptM readDir))
    (isDirLiftM isDir) (readOptM readFile) (isPidActiveM readFile) home

theorem readRunClaimsPortM_eq {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (readFile : System.FilePath → m String)
    (home : String) :
    readRunClaimsPortM pathExists readDir isDir readFile home =
      readRunClaimsM (pathExistsLiftM pathExists) (readSubdirsM (readDirOptM readDir))
        (isDirLiftM isDir) (readOptM readFile) (isPidActiveM readFile) home := rfl

theorem readRunClaimsPortM_no_runs_dir {ε : Type}
    (pathExists : System.FilePath → Id Bool)
    (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (isDir : System.FilePath → Id Bool)
    (readFile : System.FilePath → Except ε String)
    (home : String)
    (h : pathExists (System.FilePath.mk (LungSpec.ServeRun.runsDir home)) = false) :
    readRunClaimsPortM (m := Except ε) pathExists readDir isDir readFile home = .ok ([], []) := by
  have hlift : pathExistsLiftM (m := Except ε) pathExists (LungSpec.ServeRun.runsDir home) = pure false := by
    simp [pathExistsLiftM, h]; rfl
  exact readRunClaimsM_no_runs_dir (pathExistsLiftM pathExists) (readSubdirsM (readDirOptM readDir))
    (isDirLiftM isDir) (readOptM readFile) (isPidActiveM readFile) home hlift

/-- Inspect one directory entry under `root` into a `Candidate` directly from `symlinkMetadata`
and `readFile` ports, failing closed when metadata is unreadable. -/
def readCandidatePortM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) : m Candidate :=
  readCandidateM (symlinkMetadataOptM symlinkMetadata) (readOptM readFile) (isPidActiveM readFile)
    root activePidPaths e

theorem readCandidatePortM_eq {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) :
    readCandidatePortM symlinkMetadata readFile root activePidPaths e =
      readCandidateM (symlinkMetadataOptM symlinkMetadata) (readOptM readFile) (isPidActiveM readFile)
        root activePidPaths e := rfl

theorem readCandidatePortM_no_meta {ε : Type}
    (symlinkMetadata : System.FilePath → Except ε IO.FS.Metadata)
    (readFile : System.FilePath → Except ε String)
    (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry)
    (err : ε) (h : symlinkMetadata e.path = .error err) :
    readCandidatePortM symlinkMetadata readFile root activePidPaths e =
      .ok { name := e.fileName, isDir := false, isSymlink := false, hasActivePid := false, mtime := none } :=
  readCandidateM_no_meta (symlinkMetadataOptM symlinkMetadata) (readOptM readFile) (isPidActiveM readFile)
    root activePidPaths e (symlinkMetadataOptM_err symlinkMetadata e.path err h)

/-- List entries directly under `root` in deterministic filename order from raw filesystem ports,
returning `none` when `root` cannot be read (fail-closed). -/
def listCandidatesPortM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (root : String) (activePidPaths : List String) : m (Option (List Candidate)) :=
  listCandidatesM (readDirOptM readDir) (symlinkMetadataOptM symlinkMetadata) (readOptM readFile)
    (isPidActiveM readFile) root activePidPaths

theorem listCandidatesPortM_eq {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (root : String) (activePidPaths : List String) :
    listCandidatesPortM readDir symlinkMetadata readFile root activePidPaths =
      listCandidatesM (readDirOptM readDir) (symlinkMetadataOptM symlinkMetadata) (readOptM readFile)
        (isPidActiveM readFile) root activePidPaths := rfl

theorem listCandidatesPortM_err {ε : Type}
    (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (symlinkMetadata : System.FilePath → Except ε IO.FS.Metadata)
    (readFile : System.FilePath → Except ε String)
    (root : String) (activePidPaths : List String)
    (err : ε) (h : readDir root = .error err) :
    listCandidatesPortM readDir symlinkMetadata readFile root activePidPaths = .ok none :=
  listCandidatesM_none (readDirOptM readDir) (symlinkMetadataOptM symlinkMetadata) (readOptM readFile)
    (isPidActiveM readFile) root activePidPaths (readDirOptM_err readDir root err h)

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under `home`
directly from raw filesystem, clock, log, and removal ports. -/
def sweepWithPortM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    [ToString ε]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (removeDirAll : System.FilePath → m Unit)
    (prof : Json) (home : String) (say : String → m Unit) (clock : m Nat) : m SweepResult :=
  sweepWithM (readRunClaimsPortM pathExists readDir isDir readFile)
    (listCandidatesPortM readDir symlinkMetadata readFile) clock say (removeDirM removeDirAll) prof home

theorem sweepWithPortM_eq {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    [ToString ε]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (removeDirAll : System.FilePath → m Unit)
    (prof : Json) (home : String) (say : String → m Unit) (clock : m Nat) :
    sweepWithPortM pathExists readDir isDir symlinkMetadata readFile removeDirAll prof home say clock =
      sweepWithM (readRunClaimsPortM pathExists readDir isDir readFile)
        (listCandidatesPortM readDir symlinkMetadata readFile) clock say (removeDirM removeDirAll) prof home := rfl

theorem sweepWithPortM_no_root {m base : Type → Type} {ε : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (removeDirAll : System.FilePath → m Unit)
    (prof : Json) (home : String) (say : String → m Unit) (clock : m Nat)
    (hroot : tmpOfProfile prof = none) :
    sweepWithPortM pathExists readDir isDir symlinkMetadata readFile removeDirAll prof home say clock =
      (do let _ ← clock; pure {}) :=
  sweepWithM_no_root (readRunClaimsPortM pathExists readDir isDir readFile)
    (listCandidatesPortM readDir symlinkMetadata readFile) clock say (removeDirM removeDirAll) prof home hroot

theorem sweepWithPortM_no_grace {m base : Type → Type} {ε : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (pathExists : System.FilePath → base Bool)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (isDir : System.FilePath → base Bool)
    (symlinkMetadata : System.FilePath → m IO.FS.Metadata)
    (readFile : System.FilePath → m String)
    (removeDirAll : System.FilePath → m Unit)
    (prof : Json) (home r : String) (say : String → m Unit) (clock : m Nat)
    (hroot : tmpOfProfile prof = some r) (hgrace : scratchGraceOfProfile prof = none) :
    sweepWithPortM pathExists readDir isDir symlinkMetadata readFile removeDirAll prof home say clock =
      (do let _ ← clock; say refusal; pure { said := [refusal], removed := [], failed := [] }) :=
  sweepWithM_no_grace (readRunClaimsPortM pathExists readDir isDir readFile)
    (listCandidatesPortM readDir symlinkMetadata readFile) clock say (removeDirM removeDirAll)
    prof home r hroot hgrace

theorem sweepWithPortM_list_err {ε : Type} [ToString ε]
    (pathExists : System.FilePath → Id Bool)
    (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (isDir : System.FilePath → Id Bool)
    (symlinkMetadata : System.FilePath → Except ε IO.FS.Metadata)
    (readFile : System.FilePath → Except ε String)
    (removeDirAll : System.FilePath → Except ε Unit)
    (prof : Json) (home r : String) (g : Nat)
    (say : String → Except ε Unit) (clock : Except ε Nat)
    (hroot : tmpOfProfile prof = some r) (hgrace : scratchGraceOfProfile prof = some g)
    (hruns : pathExists (System.FilePath.mk (LungSpec.ServeRun.runsDir home)) = false)
    (herr : ∃ err, readDir r = .error err) :
    sweepWithPortM (m := Except ε) pathExists readDir isDir symlinkMetadata readFile removeDirAll
      prof home say clock = (do let _ ← clock; pure {}) := by
  obtain ⟨err, herr'⟩ := herr
  exact sweepWithM_list_failed (readRunClaimsPortM pathExists readDir isDir readFile)
    (listCandidatesPortM readDir symlinkMetadata readFile) clock say (removeDirM removeDirAll)
    prof home r g [] [] hroot hgrace
    (readRunClaimsPortM_no_runs_dir pathExists readDir isDir readFile home hruns)
    (listCandidatesPortM_err readDir symlinkMetadata readFile r [] err herr')

/-! ## Non-vacuity witnesses for port bindings -/

example : nowSecondsM (m := Id) (Std.Time.Timestamp.ofSecondsSinceUnixEpoch 12345) = 12345 := rfl
example : pathExistsLiftM (m := Id) (base := Id) (fun _ => true) "/h/.lung/runs" = true := rfl
example : isDirLiftM (m := Except String) (base := Id) (fun _ => true) "/h/.lung/runs" = .ok true :=
  isDirLiftM_except (fun _ => true) "/h/.lung/runs"
example : isPidActiveM (fun _ => (Except.error "enoent" : Except String String)) 42 = .ok false :=
  isPidActiveM_err _ 42 "enoent" rfl
example : isPidActiveM (fun _ => (Except.ok (LungSpec.Reattach.statText "sleep" 'Z' 1) : Except String String)) 42 = .ok false :=
  isPidActiveM_zombie _ 42 rfl
example : isPidActiveM (fun _ => (Except.ok (LungSpec.Reattach.statText "sleep" 'S' 1) : Except String String)) 42 = .ok true :=
  isPidActiveM_alive _ 42 rfl
example : readRunClaimsPortM (m := Except String) (base := Id) (fun _ => false) (fun _ => .ok #[])
    (fun _ => true) (fun _ => .ok "") "/h/.lung" = .ok ([], []) :=
  readRunClaimsPortM_no_runs_dir _ _ _ _ "/h/.lung" rfl
example : readCandidatePortM (fun _ => (Except.error "enoent" : Except String IO.FS.Metadata))
    (fun _ => .ok "") "/var/tmp" [] (IO.FS.DirEntry.mk ⟨"/var/tmp"⟩ "lung-run.1") =
    .ok { name := "lung-run.1", isDir := false, isSymlink := false, hasActivePid := false, mtime := none } :=
  readCandidatePortM_no_meta _ _ "/var/tmp" [] _ "enoent" rfl
example : listCandidatesPortM (fun _ => (Except.error "enoent" : Except String (Array IO.FS.DirEntry)))
    (fun _ => .error "enoent") (fun _ => .error "enoent") "/var/tmp" [] = .ok none :=
  listCandidatesPortM_err _ _ _ "/var/tmp" [] "enoent" rfl
example : sweepWithPortM (m := Except String) (base := Id) (fun _ => false) (fun _ => .error "enoent")
    (fun _ => false) (fun _ => .error "enoent") (fun _ => .error "enoent") (fun _ => .ok ())
    (Json.mkObj []) "/h/.lung" (fun _ => .ok ()) (Except.ok 1000) = .ok {} :=
  sweepWithPortM_no_root _ _ _ _ _ _ (Json.mkObj []) "/h/.lung" _ (Except.ok 1000) rfl
example : sweepWithPortM (m := Except String) (base := Id) (fun _ => false) (fun _ => .error "enoent")
    (fun _ => false) (fun _ => .error "enoent") (fun _ => .error "enoent") (fun _ => .ok ())
    (Json.mkObj [("tmp", "/var/tmp")]) "/h/.lung" (fun _ => .ok ()) (Except.ok 1000) =
    .ok { said := [refusal], removed := [], failed := [] } :=
  sweepWithPortM_no_grace _ _ _ _ _ _ (Json.mkObj [("tmp", "/var/tmp")]) "/h/.lung" "/var/tmp" _ (Except.ok 1000) rfl rfl
example : sweepWithPortM (m := Except String) (base := Id) (fun _ => false) (fun _ => .error "enoent")
    (fun _ => false) (fun _ => .error "enoent") (fun _ => .error "enoent") (fun _ => .ok ())
    (Json.mkObj [("tmp", "/var/tmp"), ("scratch_grace_s", 60)]) "/h/.lung" (fun _ => .ok ()) (.ok 1000) =
    .ok {} :=
  sweepWithPortM_list_err _ _ _ _ _ _ (Json.mkObj [("tmp", "/var/tmp"), ("scratch_grace_s", 60)])
    "/h/.lung" "/var/tmp" 60 _ (.ok 1000) rfl rfl rfl ⟨"enoent", rfl⟩


/-! ## IO bindings for host `System.FilePath`, `IO.FS`, and `Std.Time.Timestamp` -/

/-- Runtime clock source in `IO`: current epoch seconds. -/
def ioNowSeconds : IO Nat :=
  nowSecondsM Std.Time.Timestamp.now

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`) in `IO`. -/
def ioIsPidActive (pid : Nat) : IO Bool :=
  isPidActiveM IO.FS.readFile pid

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID scratch paths in `IO`. -/
def ioReadRunClaims (home : String) : IO (List String × List String) :=
  readRunClaimsPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
    IO.FS.readFile home

/-- Inspect one directory entry under `root` into a `Candidate` in `IO`, failing closed on unreadable metadata. -/
def ioReadCandidate (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) : IO Candidate :=
  readCandidatePortM System.FilePath.symlinkMetadata IO.FS.readFile root activePidPaths e

/-- List entries directly under `root` in deterministic filename order in `IO`, failing closed (`none`)
when `root` does not exist or cannot be read. -/
def ioListCandidates (root : String) (activePidPaths : List String) : IO (Option (List Candidate)) :=
  listCandidatesPortM System.FilePath.readDir System.FilePath.symlinkMetadata IO.FS.readFile root activePidPaths

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under `home` in `IO`. -/
def ioSweepWith (prof : Json) (home : String) (say : String → IO Unit)
    (clock : IO Nat := ioNowSeconds) : IO SweepResult :=
  sweepWithPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
    System.FilePath.symlinkMetadata IO.FS.readFile IO.FS.removeDirAll prof home say clock

theorem ioNowSeconds_eq :
    ioNowSeconds = nowSecondsM Std.Time.Timestamp.now := rfl

theorem ioIsPidActive_eq (pid : Nat) :
    ioIsPidActive pid = isPidActiveM IO.FS.readFile pid := rfl

theorem ioReadRunClaims_eq (home : String) :
    ioReadRunClaims home =
      readRunClaimsPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
        IO.FS.readFile home := rfl

theorem ioReadCandidate_eq (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) :
    ioReadCandidate root activePidPaths e =
      readCandidatePortM System.FilePath.symlinkMetadata IO.FS.readFile root activePidPaths e := rfl

theorem ioListCandidates_eq (root : String) (activePidPaths : List String) :
    ioListCandidates root activePidPaths =
      listCandidatesPortM System.FilePath.readDir System.FilePath.symlinkMetadata IO.FS.readFile
        root activePidPaths := rfl

theorem ioSweepWith_eq (prof : Json) (home : String) (say : String → IO Unit) (clock : IO Nat) :
    ioSweepWith prof home say clock =
      sweepWithPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
        System.FilePath.symlinkMetadata IO.FS.readFile IO.FS.removeDirAll prof home say clock := rfl

/-- Non-vacuity witnesses for IO wrapper equations. -/
example :
    ioNowSeconds = nowSecondsM Std.Time.Timestamp.now ∧
    ioIsPidActive 1 = isPidActiveM IO.FS.readFile 1 ∧
    ioReadRunClaims "/h/.lung" =
      readRunClaimsPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
        IO.FS.readFile "/h/.lung" ∧
    ioReadCandidate "/var/tmp" [] (IO.FS.DirEntry.mk ⟨"/var/tmp"⟩ "lung-run.1") =
      readCandidatePortM System.FilePath.symlinkMetadata IO.FS.readFile
        "/var/tmp" [] (IO.FS.DirEntry.mk ⟨"/var/tmp"⟩ "lung-run.1") ∧
    ioListCandidates "/var/tmp" [] =
      listCandidatesPortM System.FilePath.readDir System.FilePath.symlinkMetadata IO.FS.readFile
        "/var/tmp" [] ∧
    ioSweepWith (Json.mkObj []) "/h/.lung" (fun _ => pure ()) (pure 1000) =
      sweepWithPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
        System.FilePath.symlinkMetadata IO.FS.readFile IO.FS.removeDirAll
        (Json.mkObj []) "/h/.lung" (fun _ => pure ()) (pure 1000) :=
  ⟨ioNowSeconds_eq, ioIsPidActive_eq 1, ioReadRunClaims_eq "/h/.lung",
   ioReadCandidate_eq "/var/tmp" [] _, ioListCandidates_eq "/var/tmp" [],
   ioSweepWith_eq (Json.mkObj []) "/h/.lung" _ (pure 1000)⟩

end LungSpec.ScratchSweep

