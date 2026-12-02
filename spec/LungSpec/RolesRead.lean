import LungSpec.SessionRound
import LungSpec.ReviewTool
import LungSpec.Outcome
import LungSpec.Codec
import LungSpec.Instructions
import LungSpec.Preamble
import LungSpec.RoleSetup
/-! # LungSpec.RolesRead: what `Lung.Roles` decided, as pure functions (decision 0043)

`Lung.Roles` opens the queue journal, builds the Python sandbox config and role setup, and builds the interpreter environment (`buildEnv`): it opens the store, the reasoning log, the sandbox, and the journal handles and fills records. What it DECIDED is here, as total functions of typed data, so that the handler only reads the environment, performs I/O, and moves values:

* `soloKit`: a kit is a solo coder's iff it has no members and has a sandbox (the one `solo` that the session switch and the outcome contract take);
* `sessionOn`, `outcomesOf`: the session switch and the typed-outcome contract as one run reads them (on for every solo coder; a reviewer has neither);
* `workdirOf`: the verifier's working directory (`LUNG_WORKDIR`, default `.`);
* `initialReminders`: the no-finish reminder state a run starts in (none given);
* `cachedPercent`: the share of the prompt tokens served from the cache, whole percent, 0 when there was no prompt;
* `crashAfterOf`: the simulated-crash threshold (`LUNG_CRASH_AFTER`), `none` when unset or not a natural number;
* `queueRecords`, `ofKind`: the queue journal's `.record` projection and kind filter;
* `PyConfigPrep`, `pyConfigOf`: the Python sandbox configuration prepared from `RoleSetup.SoloSetup`, discovered skills, seen `AGENTS.md` files, timeout, and `LUNG_OAUTH_DIR`;
* `kitSysText`, `withInstructions`: the role's system prompt assembly (preamble, outcome/reviewer notes, orientation, and optional `LUNG_INSTRUCTIONS` text).

Proved, each beside a non-vacuity witness: `soloKit_iff`, `sessionOn_reviewer`, `sessionOn_iff`, `outcomesOf_reviewer`, `outcomesOf_solo`, `outcomesOf_off`, `workdirOf_unset`,
`workdirOf_set`, `initialReminders_none`, `cachedPercent_zero_prompt`, `cachedPercent_le`, `crashAfterOf_none`, `crashAfterOf_set`, `crashAfterOf_invalid`,
`queueRecords_empty`, `queueRecords_mem_iff`, `queueRecords_size_le`, `ofKind_empty`, `ofKind_mem_iff`, `ofKind_size_le`, `ofKind_queueRecords_mem_iff`,
`pyConfigOf_skills_safe`, `pyConfigOf_oauthDir_unset`, `pyConfigOf_oauthDir_set`, `pyConfigOf_agentsSeen_empty`, `pyConfigOf_workReadOnly`, `pyConfigOf_network`, `pyConfigOf_timeoutMs`,
`kitSysText_solo`, `kitSysText_reviewer`, `withInstructions_none`, `withInstructions_some`.

Not proved: that `buildEnv`, `openQueue`, and `setupFor`/`setupKit` pass these values to the fields they are named for (`scripts/test_*.sh` runs the binary). -/
namespace LungSpec.RolesRead
open LungSpec

/-- A solo coder's kit: no members, and a sandbox. -/
def soloKit (hasMembers hasSandbox : Bool) : Bool := !hasMembers && hasSandbox

theorem soloKit_iff (m s : Bool) : soloKit m s = true ↔ m = false ∧ s = true := by
  cases m <;> cases s <;> simp [soloKit]

example : soloKit false true = true := by decide
example : soloKit true true = false := by decide

/-- The session mode of a run: `--session` on a solo kit that is not a reviewer. -/
def sessionOn (sessionFlag reviewer hasMembers hasSandbox : Bool) : Bool :=
  SessionRound.on sessionFlag reviewer (soloKit hasMembers hasSandbox)

theorem sessionOn_reviewer (sessionFlag m s : Bool) : sessionOn sessionFlag true m s = false := by
  simp [sessionOn, SessionRound.on, SessionRound.enabled]

theorem sessionOn_iff (sessionFlag reviewer m s : Bool) :
    sessionOn sessionFlag reviewer m s = true ↔ sessionFlag = true ∧ reviewer = false ∧ m = false ∧ s = true := by
  cases sessionFlag <;> cases reviewer <;> cases m <;> cases s <;> simp [sessionOn, SessionRound.on, SessionRound.enabled, soloKit]

example : sessionOn true false false true = true := by decide
example : sessionOn true false true true = false := by decide
example : sessionOn false false false true = false := by decide

/-- The typed-outcome contract of a run: off for a reviewer, else on for a solo kit. -/
def outcomesOf (reviewer hasMembers hasSandbox : Bool) : Bool :=
  ReviewTool.outcomesOn reviewer (soloKit hasMembers hasSandbox)

theorem outcomesOf_reviewer (m s : Bool) : outcomesOf true m s = false := rfl

theorem outcomesOf_solo : outcomesOf false false true = true := rfl

theorem outcomesOf_off (m : Bool) : outcomesOf false m false = false := by
  simp [outcomesOf, ReviewTool.outcomesOn, soloKit, Outcome.enabled]

example : outcomesOf false false true = true := by decide
example : outcomesOf true false true = false := by decide

/-- The verifier's working directory: `LUNG_WORKDIR`, else the current directory `.`. -/
def workdirOf (v : Option String) : String := v.getD "."

theorem workdirOf_unset : workdirOf none = "." := rfl

theorem workdirOf_set (p : String) : workdirOf (some p) = p := rfl

/-- The no-finish reminder state a run starts in: none given. -/
def initialReminders : Outcome.Reminders := .none

theorem initialReminders_none : initialReminders = Outcome.Reminders.none := rfl

example : Outcome.noFinishStep true initialReminders = .remind := by decide

/-- The share of prompt tokens served from the cache, whole percent; 0 when there was no prompt. -/
def cachedPercent (prompt cached : Nat) : Nat := if prompt > 0 then cached * 100 / prompt else 0

theorem cachedPercent_zero_prompt (cached : Nat) : cachedPercent 0 cached = 0 := by simp [cachedPercent]

theorem cachedPercent_le (prompt cached : Nat) (h : cached ≤ prompt) : cachedPercent prompt cached ≤ 100 := by
  unfold cachedPercent
  split
  · rename_i hp
    apply (Nat.div_le_iff_le_mul_add_pred hp).2
    omega
  · omega

example : cachedPercent 200 50 = 25 := by decide

/-- The simulated-crash threshold from `LUNG_CRASH_AFTER`: a natural number when set and decimal, else `none`. -/
def crashAfterOf (v : Option String) : Option Nat := v.bind String.toNat?

theorem crashAfterOf_none : crashAfterOf none = none := rfl

theorem crashAfterOf_set (s : String) (n : Nat) (h : s.toNat? = some n) :
    crashAfterOf (some s) = some n := h

theorem crashAfterOf_invalid (s : String) (h : s.toNat? = none) :
    crashAfterOf (some s) = none := h

example : crashAfterOf (some "3") = some 3 := crashAfterOf_set _ _ (Nat.toNat?_repr 3)
example : crashAfterOf (some "x") = none := by
  apply crashAfterOf_invalid
  rw [← String.toNat?_toSlice, String.Slice.toNat?_eq_none_iff, Bool.eq_false_iff]
  intro h
  rw [String.Slice.isNat_iff] at h
  simp at h

/-- The queue journal's `.record` projection: keeps only `.record k j` entries as `(k, j)` pairs. -/
def queueRecords (entries : Array Entry) : Array (String × String) :=
  entries.filterMap fun | .record k j => some (k, j) | _ => none

theorem queueRecords_empty : queueRecords #[] = #[] := rfl

theorem queueRecords_size_le (entries : Array Entry) : (queueRecords entries).size ≤ entries.size :=
  Array.size_filterMap_le

theorem queueRecords_mem_iff (entries : Array Entry) (k j : String) :
    (k, j) ∈ (queueRecords entries).toList ↔ Entry.record k j ∈ entries.toList := by
  simp only [queueRecords, Array.toList_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hmap⟩
    cases e <;> simp at hmap
    rcases hmap with ⟨rfl, rfl⟩
    exact he
  · intro he
    exact ⟨.record k j, he, rfl⟩

example : queueRecords #[.header "h", .record "task" "t1", .put 1 "x", .record "ask" "a1"] =
    #[("task", "t1"), ("ask", "a1")] := by
  simp [queueRecords]

/-- Filter queue records by `kind`, returning the JSON payloads in order. -/
def ofKind (all : Array (String × String)) (kind : String) : Array String :=
  all.filterMap fun (k, j) => if k == kind then some j else none

theorem ofKind_empty (kind : String) : ofKind #[] kind = #[] := rfl

theorem ofKind_size_le (all : Array (String × String)) (kind : String) : (ofKind all kind).size ≤ all.size :=
  Array.size_filterMap_le

theorem ofKind_mem_iff (all : Array (String × String)) (kind j : String) :
    j ∈ (ofKind all kind).toList ↔ (kind, j) ∈ all.toList := by
  simp only [ofKind, Array.toList_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, j'⟩, hmem, hmap⟩
    by_cases hk : k = kind
    · subst hk; simp at hmap; subst hmap; exact hmem
    · have hbeq : (k == kind) = false := beq_false_of_ne hk
      simp [hbeq] at hmap
  · intro hmem
    exact ⟨(kind, j), hmem, by simp⟩

theorem ofKind_queueRecords_mem_iff (entries : Array Entry) (kind j : String) :
    j ∈ (ofKind (queueRecords entries) kind).toList ↔ Entry.record kind j ∈ entries.toList := by
  rw [ofKind_mem_iff, queueRecords_mem_iff]

example : ofKind #[("task", "a"), ("ask", "b"), ("task", "c")] "task" = #["a", "c"] := by decide

/-- The pure preparation for `Lung.Py.Config`: every field derived from `RoleSetup.SoloSetup`,
discovered skills, seen `AGENTS.md` files, timeout, and `LUNG_OAUTH_DIR`. -/
structure PyConfigPrep where
  store        : System.FilePath
  workdir      : System.FilePath
  skills       : Array (String × System.FilePath)
  agentsSeen   : String
  workReadOnly : Bool
  protect      : Array System.FilePath
  roExtra      : Array System.FilePath
  pathExtra    : String
  network      : Bool
  oauthDir     : String
  timeoutMs    : Nat

/-- Prepare `PyConfigPrep` from a solo role's setup and the discovered workspace inputs. -/
def pyConfigOf (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) : PyConfigPrep :=
  let skills := (Instructions.skillsOf found.toList).1
  { store        := System.FilePath.mk s.state
    workdir      := System.FilePath.mk s.work
    skills       := (skills.map fun k => (k.name, k.dir)).toArray
    agentsSeen   := ":".intercalate (seen.toList.map (·.toString))
    workReadOnly := s.workReadOnly
    protect      := (s.protect.map System.FilePath.mk).toArray
    roExtra      := (s.readOnlyPaths.map System.FilePath.mk).toArray
    pathExtra    := s.pathExtra
    network      := s.network
    oauthDir     := oauthDirEnv.getD ""
    timeoutMs    := timeoutMs }

theorem pyConfigOf_skills_safe (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    ∀ p ∈ (pyConfigOf s found seen timeoutMs oauthDirEnv).skills.toList, Jail.safeComponent p.1 = true := by
  intro p hp
  simp only [pyConfigOf, List.toList_toArray, List.mem_map] at hp
  rcases hp with ⟨k, hk, rfl⟩
  exact Instructions.stack_vet_safe found.toList k hk

theorem pyConfigOf_oauthDir_unset (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) :
    (pyConfigOf s found seen timeoutMs none).oauthDir = "" := rfl

theorem pyConfigOf_oauthDir_set (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (d : String) :
    (pyConfigOf s found seen timeoutMs (some d)).oauthDir = d := rfl

theorem pyConfigOf_agentsSeen_empty (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found #[] timeoutMs oauthDirEnv).agentsSeen = "" := rfl

theorem pyConfigOf_workReadOnly (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).workReadOnly = s.workReadOnly := rfl

theorem pyConfigOf_network (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).network = s.network := rfl

theorem pyConfigOf_timeoutMs (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).timeoutMs = timeoutMs := rfl

example :
    let s : RoleSetup.SoloSetup := { work := "/w", state := "/s", readOnlyPaths := ["/ro"], protect := [".git"], workReadOnly := false, pathExtra := "", network := false, workNamed := none }
    (pyConfigOf s #[] #[] 5000 (some "/oauth")).oauthDir = "/oauth" := by decide

/-- The role's initial system text: preamble, typed-outcome or reviewer note, and workspace orientation. -/
def kitSysText (reviewer : Bool) (orient : String) : String :=
  Preamble.nativePreamble ++ Outcome.sysNote (Outcome.enabled (!reviewer)) ++ ReviewTool.sysNote reviewer ++ orient

theorem kitSysText_solo (orient : String) :
    kitSysText false orient = Preamble.nativePreamble ++ Outcome.sysNote true ++ orient := by
  simp [kitSysText, Outcome.enabled, ReviewTool.sysNote]

theorem kitSysText_reviewer (orient : String) :
    kitSysText true orient = Preamble.nativePreamble ++ ReviewTool.sysNote true ++ orient := by
  simp [kitSysText, Outcome.enabled, Outcome.sysNote]

example : ∃ rest, kitSysText true "OR" = Preamble.nativePreamble ++ rest :=
  ⟨ReviewTool.sysNote true ++ "OR", by simp [kitSysText_reviewer, String.append_assoc]⟩

/-- Append optional `LUNG_INSTRUCTIONS` text to the kit's system prompt. -/
def withInstructions (base : String) (extra : Option String) : String :=
  match extra with
  | some text => base ++ "\n\n" ++ text
  | none => base

theorem withInstructions_none (base : String) : withInstructions base none = base := rfl

theorem withInstructions_some (base text : String) : withInstructions base (some text) = base ++ "\n\n" ++ text := rfl

example : withInstructions "sys" (some "extra") = "sys\n\nextra" := by decide
example : withInstructions "sys" none = "sys" := by decide

end LungSpec.RolesRead
