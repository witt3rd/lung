/-! # LungSpec.ValidateMemo: a validation stage is reused exactly when what it reads is byte-identical

The general rule for skipping a validation after the base moved (decision 0044), for ANY kind of software project: a validation stage is a command that reads some files; its result is a
function of the CONTENT of what it reads. If a stage ran before, and everything it reads, and the set of files its patterns match, is byte-identical now, running it again cannot give another
answer, so the earlier answer stands. Nothing here names a language, a build system or a file type: only paths and content digests.

The model:
* a `View` is what a stage can see of a tree: the digest of the content at each path, `none` where nothing is;
* a `Stage` has a name, whether it is `pure` (it ran with nothing but its declared inputs visible, no clock, no network: only then may it be reused), the patterns it reads as a function `expand`
  from a view to the concrete paths they match NOW (so a NEW file a pattern matches changes the set), and `run`, the stage's denotation: its verdict on a view;
* a `Record` is what a run left: the stage, the paths it read with the digest of each, the identity of its command and tools (`env`), and the verdict.

`answer` says `some g` (reuse the verdict `g`) or `none` (run it). It is a pure function of the stage, the view, the environment and the store of records: nothing is read from words.

What is proved, and what is assumed (the assumption is a property of the sandbox and is enforced by it, not trusted):
* `Faithful`: the stage's verdict depends only on the paths it expands to and their contents (the sandbox shows the stage nothing else, so a read outside the declaration fails the stage);
* `answer_sound`: under `Faithful` and a store of honest records (each is what a real run of that stage left), a reuse answer IS the verdict a fresh run would give. Rules out reusing an answer
  for different inputs;
* `answer_complete`: a record of the same inputs is always found. Rules out a needless rerun when nothing it reads changed;
* `impure_runs`: a stage that is not pure is never reused; `no_record_runs`: with no matching record the answer is `run` (fail closed);
* `verdict_eq_full`: the verdict of a plan that reuses where it may and runs where it must equals the verdict of running every stage. This is the claim that memoizing Tier 1 changes nothing
  about what lands: it changes only how much is run. -/
namespace LungSpec.ValidateMemo

/-- A path in a tree, and the digest of a content: both carried verbatim, never parsed. -/
abbrev Path := String
abbrev Digest := String

/-- What a stage sees of a tree: the digest of the content at each path, `none` where there is nothing. -/
abbrev View := Path → Option Digest

/-- A view built from the (path, digest) pairs of a tree; the first pair for a path wins. -/
def View.ofList (xs : List (Path × Digest)) : View := fun p => (xs.find? (fun q => q.1 == p)).map (·.2)

/-- A validation stage. `expand` is the paths its read patterns match in a view, in a fixed order; `run` is its verdict on a view (the model of the command run in a sandbox that shows it only
what `expand` names); `pure` says it ran hermetically, so its result may be reused. -/
structure Stage where
  name : String
  pure : Bool
  expand : View → List Path
  run : View → Bool

/-- What a run left: the stage, each path it read with the digest it had, the identity of its command and tools, and the verdict. -/
structure Record where
  stage : String
  seen : List (Path × Option Digest)
  env : Digest
  result : Bool

/-- The record a run of `s` on view `v` leaves, under environment `env`. -/
def recordOf (s : Stage) (v : View) (env : Digest) : Record :=
  ⟨s.name, (s.expand v).map (fun p => (p, v p)), env, s.run v⟩

/-- A record answers a stage on a view when it is of the same stage and environment, read exactly the paths the patterns match NOW, and every one has the digest it had. -/
def Record.matches (r : Record) (s : Stage) (v : View) (env : Digest) : Bool :=
  r.stage == s.name && r.env == env && r.seen.map Prod.fst == s.expand v && r.seen.all (fun q => v q.1 == q.2)

/-- **The answer**: `some g` reuses verdict `g`; `none` runs the stage. A stage that is not pure always runs. -/
def answer (s : Stage) (v : View) (env : Digest) (store : List Record) : Option Bool :=
  if s.pure then (store.find? (fun r => r.matches s v env)).map (·.result) else none

/-- **A stage that is not pure is never reused.** Rules out reusing a verdict that depended on a clock, the network or anything undeclared. -/
theorem impure_runs (s : Stage) (v : View) (env : Digest) (store : List Record) (h : s.pure = false) :
    answer s v env store = none := by
  simp [answer, h]

/-- **No matching record, no reuse**: the answer is `run` (fail closed). -/
theorem no_record_runs (s : Stage) (v : View) (env : Digest) (store : List Record)
    (h : ∀ r ∈ store, r.matches s v env = false) : answer s v env store = none := by
  unfold answer
  split
  · rw [List.find?_eq_none.mpr (fun r hr => by simp [h r hr])]; rfl
  · rfl

/-- The assumption, as a property of the stage: its verdict depends only on the paths it expands to and their contents. The sandbox enforces it: the stage sees nothing else, so a read outside
what the patterns match fails the stage instead of changing its verdict. -/
def Faithful (s : Stage) : Prop :=
  ∀ v v' : View, s.expand v = s.expand v' → (∀ p ∈ s.expand v, v p = v' p) → s.run v = s.run v'

/-- **Reuse is sound.** If the stage is faithful and every record of it in the store is what a real run left, a reuse answer is the verdict a fresh run on this view gives. Rules out
answering with a verdict computed on different inputs. -/
theorem answer_sound (s : Stage) (v : View) (env : Digest) (store : List Record) (hf : Faithful s)
    (hh : ∀ r ∈ store, r.stage = s.name → r.env = env → ∃ v0, r = recordOf s v0 env)
    (g : Bool) (h : answer s v env store = some g) : s.run v = g := by
  unfold answer at h
  split at h
  · cases hfind : store.find? (fun r => r.matches s v env) with
    | none => rw [hfind] at h; simp at h
    | some r =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hmem : r ∈ store := List.mem_of_find?_eq_some hfind
      have hm : r.matches s v env = true := by simpa using List.find?_some hfind
      simp only [Record.matches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
      obtain ⟨⟨⟨hst, henv⟩, hpaths⟩, hdig⟩ := hm
      obtain ⟨v0, rfl⟩ := hh r hmem hst henv
      simp only [recordOf, List.map_map, Function.comp_def, List.map_id'] at hpaths
      have hexp : s.expand v0 = s.expand v := hpaths
      have hsame : ∀ p ∈ s.expand v0, v0 p = v p := by
        intro p hp
        have := hdig (p, v0 p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simpa using this.symm
      have := hf v0 v hexp hsame
      simp only [recordOf] at h
      rw [← h, this]
  · simp at h

/-- **Nothing it reads changed, so it is reused**: a record of this stage on a view with the same patterns' paths and the same digests is found. Rules out a needless rerun. -/
theorem answer_complete (s : Stage) (v v0 : View) (env : Digest) (store : List Record) (hp : s.pure = true)
    (hin : recordOf s v0 env ∈ store) (hexp : s.expand v0 = s.expand v) (hsame : ∀ p ∈ s.expand v0, v0 p = v p) :
    ∃ g, answer s v env store = some g := by
  have hm : (recordOf s v0 env).matches s v env = true := by
    have h1 : ((s.expand v0).map (fun p => (p, v0 p))).map Prod.fst = s.expand v := by
      simpa [List.map_map, Function.comp_def] using hexp
    have h2 : ((s.expand v0).map (fun p => (p, v0 p))).all (fun q => v q.1 == q.2) = true := by
      simp only [List.all_eq_true, List.mem_map]
      rintro q ⟨p, hpm, rfl⟩
      simpa using (hsame p hpm).symm
    simp [recordOf, Record.matches, h1, h2]
  have hsome : (store.find? (fun r => r.matches s v env)).isSome = true := by
    rw [List.find?_isSome]; exact ⟨_, hin, hm⟩
  unfold answer
  split
  · cases hf : store.find? (fun r => r.matches s v env) with
    | none => rw [hf] at hsome; simp at hsome
    | some r => exact ⟨r.result, by simp⟩
  · rename_i hn; exact absurd hp hn

/-- The verdict of a plan over several stages: each stage's reused verdict where the store has one, else its fresh run, all of them green. -/
def verdict (stages : List Stage) (v : View) (env : Digest) (store : Stage → List Record) : Bool :=
  stages.all fun s => match answer s v env (store s) with | some g => g | none => s.run v

/-- **Memoized validation changes nothing about what lands.** If every stage is faithful and every stored record is honest, the verdict of the plan that reuses where it may equals the
verdict of running every stage on this view. Rules out a memoized Tier 1 landing something the full Tier 1 would refuse (or refusing what it would land). -/
theorem verdict_eq_full (stages : List Stage) (v : View) (env : Digest) (store : Stage → List Record)
    (hf : ∀ s ∈ stages, Faithful s)
    (hh : ∀ s ∈ stages, ∀ r ∈ store s, r.stage = s.name → r.env = env → ∃ v0, r = recordOf s v0 env) :
    verdict stages v env store = stages.all (fun s => s.run v) := by
  have key : ∀ s ∈ stages, (match answer s v env (store s) with | some g => g | none => s.run v) = s.run v := by
    intro s hs
    cases hd : answer s v env (store s) with
    | none => rfl
    | some g => exact (answer_sound s v env (store s) (hf s hs) (hh s hs) g hd).symm
  unfold verdict
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact ⟨fun h s hs => by rw [← key s hs]; exact h s hs, fun h s hs => by rw [key s hs]; exact h s hs⟩

/-! ## Non-vacuity witnesses: the hypotheses can hold -/

/-- A stage that reads the paths `a` and `b` and is green when `a` has digest `1`. -/
def demo : Stage where
  name := "demo"
  pure := true
  expand := fun _ => ["a", "b"]
  run := fun v => v "a" == some "1"

/-- The demo stage is faithful (its verdict depends only on `a`, which is among the paths it expands to). -/
theorem demo_faithful : Faithful demo := by
  intro v v' _ hsame
  have : v "a" = v' "a" := hsame "a" (by simp [demo])
  simp [demo, this]

/-- A run on a tree with `a = 1`, `b = x`, is reused on a tree where only an unread path `c` differs. -/
example : answer demo (View.ofList [("a", "1"), ("b", "x"), ("c", "new")]) "env1"
    [recordOf demo (View.ofList [("a", "1"), ("b", "x"), ("c", "old")]) "env1"] = some true := by decide

/-- ...and is NOT reused when `a` changed. -/
example : answer demo (View.ofList [("a", "2"), ("b", "x")]) "env1"
    [recordOf demo (View.ofList [("a", "1"), ("b", "x")]) "env1"] = none := by decide

/-- ...nor under another environment (other tools or another command). -/
example : answer demo (View.ofList [("a", "1"), ("b", "x")]) "env2"
    [recordOf demo (View.ofList [("a", "1"), ("b", "x")]) "env1"] = none := by decide

end LungSpec.ValidateMemo
