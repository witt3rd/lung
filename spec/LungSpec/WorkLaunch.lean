import LungSpec.WorkSpec
import LungSpec.SortCore
import LungSpec.Policy
/-! # LungSpec.WorkLaunch: how the agent is launched (decision 0043, slice 3: the harness seams, the launch string, the ambient variables it strips, the agent command)

TODAY `pool/claim` (the orchestrated block, from `launch="env ${aenv[*]}$ltail"` to `agent:{command:["bash","-c",$wrapper,"_",$tooldir,$wall], ...}`) builds the agent's launch in shell. This module STATES it as pure
functions, **unwired**: nothing imports it, and `Lung.WorkLaunchCheck` compares it with a bash replica of the claim's own lines (and the claim's own wrapper text) on a fixed corpus.

* `launch members`: `"env "`, the members `KEY=VALUE` joined by single spaces, then `tail` (`" doppler run -p fleet -c dev_work --"`, the real worker's `ltail`; the orchestrated worker is always the real one).
* `strip names session`: the ambient variable names the claim removes (`cleanenv`: `compgen -e | grep -E '^(LUNG_|MOCK_)' | LC_ALL=C sort`, without `LUNG_SESSION` when the session switch is on), sorted in byte order.
  The sort is a function WE define (`SortCore.sortBy` on `≤` of strings, which for UTF-8 is codepoint order, the byte order `LC_ALL=C sort` uses).
* `seams s`: the harness's own members, assigned AFTER the nulls: `TMPDIR`, `LUNG_TASK_JOURNALS`, `LUNG_TASK_BIN`, `LUNG_PROVIDER` (a FUNCTION OF THE MODEL SPEC, `providerOf`: never fixed by the launcher), `LUNG_TASK_LAUNCH`, `LUNG_TASK_OUTCOME`, `LUNG_TASK_SESSION`, then each of
  `LUNG_TASK_REPO`, `LUNG_TASK_RO`, `LUNG_TASK_PATH` ONLY when its value is given and non-empty (the claim's `${xro:+...}`; for the repo, `${foreign:+...}`: the caller passes `none` for a project of this tree).
* `envList names session s`: the environment as `WorkSpec.specWith` takes it: a null per stripped name, in sorted order, then the seams; `WorkSpec.envObject` gives the later-wins semantics.
* `agentCommand tooldir wall`: `["bash","-c",wrapper,"_",tooldir,wall]` (its cwd is the tool directory, the caller's).
* `wrapper`: the claim's fixed two-line bash text, verbatim.

Proved: `launch_prefix_suffix` (starts with `env `, ends with the doppler tail), `launch_members` (every member appears as `KEY=VALUE`) and `launch_members_order` (two members appear in their order), `strip_sound`
(every stripped name matches the pattern and is an input; `LUNG_SESSION` is stripped exactly when it is ambient and the switch is off), `strip_sorted` and `strip_perm` (sorted, and a permutation of the filtered input),
`seams_last_wins` (a seam's value is what the environment object holds after the nulls), `seams_order` (the first seven keys are the fixed ones in the fixed order, then the given optional ones) with `seams_optional`
(an optional key is present exactly when its value is given and non-empty), and `agentCommand_shape`. Each beside a non-vacuity witness.

**The provider follows the model** (`providerOf`, `seams_provider`, `provider_openrouter_spec`, `provider_copilot_spec`). The seam used to be the constant `openrouter`. A mock run (`lung-agent models`, `LUNG_PROVIDER=openrouter`) shows the agent
core already reads a `copilot:` model spec as the Copilot route whatever `LUNG_PROVIDER` says, so only a plain id followed the constant; but the constant still told `scripts/task` and everything it starts that the
run is OpenRouter's. The seam is now derived from the member `LUNG_MODEL` the launch carries (the last one: `modelOfMembers`) by `LungSpec.Policy.splitSpec` (`copilot:` gives `github-copilot`, anything else, an
`openrouter:` spec and a plain id, gives `openrouter`, so every vector that held an `openrouter:` spec or a plain id is byte for byte what it was). **The login is per host, not per task** (`launch_oauth_dir`): a member
`LUNG_OAUTH_DIR=<dir>` of the agent's environment is in the launch string like any other member, a PATH and never the login's contents; no seam names it (`seams_no_oauth`).

Not proved: that bash's `compgen -e`, `grep` and `sort` list the names as the suite's replica does (the suite runs the real ones), nor anything the agent does with the environment. -/
namespace LungSpec.WorkLaunch
open Lean LungSpec.WorkSpec

/-- The launcher's tail for the real worker (`ltail`, with its leading space): the key is Doppler's. -/
def tail : String := " doppler run -p fleet -c dev_work --"

/-- The fixed two-line bash text the agent's command runs (`wrapper` in the claim, verbatim, the second line indented by two spaces). -/
def wrapper : String :=
  "cd \"$1\" && timeout --kill-after=20 \"$2\" mise exec -- scripts/task \"${@:3}\" 2>&1 | while IFS= read -r l; do printf \"%s %s\\n\" \"$EPOCHREALTIME\" \"$l\"; done\n  exit \"${PIPESTATUS[0]}\""

/-- The model the launch carries: the value of the LAST member `LUNG_MODEL` (the route's model is appended after the profile's, so the last wins as `env` reads it); empty when there is none. -/
def modelOfMembers (ms : List (String × String)) : String := ms.foldl (fun acc kv => if kv.1 = "LUNG_MODEL" then kv.2 else acc) ""

/-- **The provider of a model spec** (`LungSpec.Policy.splitSpec` names it: the `copilot:` prefix is Copilot, so `github-copilot`; an `openrouter:` prefix, or no prefix at all, is `openrouter`, the seam's old
constant). -/
def providerOfSpec (spec : String) : String :=
  if (LungSpec.Policy.splitSpec spec).1 = some "copilot" then "github-copilot" else "openrouter"

/-- **The seam's provider** for a launch whose members are `ms`. -/
def providerOf (ms : List (String × String)) : String := providerOfSpec (modelOfMembers ms)

/-- One member as the launcher's word: `KEY=VALUE`. -/
def item (kv : String × String) : String := kv.1 ++ "=" ++ kv.2

/-- The launch with its tail open (the suite's mutant drops it). -/
def launchWith (t : String) (members : List (String × String)) : String :=
  "env " ++ " ".intercalate (members.map item) ++ t

/-- **The launch string** (`launch="env ${aenv[*]}$ltail"`). -/
def launch (members : List (String × String)) : String := launchWith tail members

/-- The launch starts with `env ` and ends with the doppler tail. -/
theorem launch_prefix_suffix (m : List (String × String)) :
    (∃ t, launch m = "env " ++ t) ∧ (∃ t, launch m = t ++ " doppler run -p fleet -c dev_work --") :=
  ⟨⟨" ".intercalate (m.map item) ++ tail, by simp [launch, launchWith, String.append_assoc]⟩,
   ⟨"env " ++ " ".intercalate (m.map item), by simp [launch, launchWith, tail]⟩⟩

example : launch [] = "env  doppler run -p fleet -c dev_work --" := rfl

example : (∃ t, launch [("A", "1")] = "env " ++ t) ∧ (∃ t, launch [("A", "1")] = t ++ " doppler run -p fleet -c dev_work --") := launch_prefix_suffix _

/-- A word of a list joined by single spaces is somewhere in the result. -/
theorem intercalate_mem (L : List String) (x : String) (h : x ∈ L) : ∃ p q, " ".intercalate L = p ++ x ++ q := by
  induction L with
  | nil => simp at h
  | cons y r ih =>
    by_cases hx : x = y
    · subst hx
      cases r with
      | nil => exact ⟨"", "", by simp⟩
      | cons z r' => exact ⟨"", " " ++ " ".intercalate (z :: r'), by simp [String.append_assoc]⟩
    · have hr : x ∈ r := by simpa [hx, eq_comm] using h
      obtain ⟨p, q, hp⟩ := ih hr
      have hne : r ≠ [] := by intro e; simp [e] at hr
      refine ⟨y ++ " " ++ p, q, ?_⟩
      rw [String.intercalate_cons_of_ne_nil hne, hp]
      simp [String.append_assoc]

/-- Two words in a list keep their order in the joined string. -/
theorem intercalate_order (A C D : List String) (a b : String) :
    ∃ p q r, " ".intercalate (A ++ a :: (C ++ b :: D)) = p ++ a ++ q ++ b ++ r := by
  induction A with
  | nil =>
    obtain ⟨p, q, hp⟩ := intercalate_mem (C ++ b :: D) b (by simp)
    refine ⟨"", " " ++ p, q, ?_⟩
    have hne : C ++ b :: D ≠ [] := by simp
    rw [List.nil_append, String.intercalate_cons_of_ne_nil hne, hp]
    simp [String.append_assoc]
  | cons y A ih =>
    obtain ⟨p, q, r, hp⟩ := ih
    refine ⟨y ++ " " ++ p, q, r, ?_⟩
    have hne : A ++ a :: (C ++ b :: D) ≠ [] := by simp
    rw [List.cons_append, String.intercalate_cons_of_ne_nil hne, hp]
    simp [String.append_assoc]

/-- **Every member appears in the launch as `KEY=VALUE`.** -/
theorem launch_members (m : List (String × String)) (kv : String × String) (h : kv ∈ m) :
    ∃ p q, launch m = p ++ (kv.1 ++ "=" ++ kv.2) ++ q := by
  obtain ⟨p, q, hp⟩ := intercalate_mem (m.map item) (item kv) (List.mem_map_of_mem h)
  exact ⟨"env " ++ p, q ++ tail, by simp [launch, launchWith, hp, item, String.append_assoc]⟩

/-- **The members keep their order**: a member that comes before another in the list comes before it in the launch. -/
theorem launch_members_order (m1 m2 m3 : List (String × String)) (a b : String × String) :
    ∃ p q r, launch (m1 ++ a :: (m2 ++ b :: m3)) = p ++ (a.1 ++ "=" ++ a.2) ++ q ++ (b.1 ++ "=" ++ b.2) ++ r := by
  obtain ⟨p, q, r, hp⟩ := intercalate_order (m1.map item) (m2.map item) (m3.map item) (item a) (item b)
  have hm : (m1 ++ a :: (m2 ++ b :: m3)).map item = m1.map item ++ item a :: (m2.map item ++ item b :: m3.map item) := by simp
  refine ⟨"env " ++ p, q, r ++ tail, ?_⟩
  unfold launch launchWith
  rw [hm, hp]
  simp [item, String.append_assoc]

example : launch [("A", "1"), ("B", "2")] = "env A=1 B=2 doppler run -p fleet -c dev_work --" := by decide

example : ∃ p q, launch [("A", "1"), ("B", "2")] = p ++ ("B" ++ "=" ++ "2") ++ q := launch_members _ ("B", "2") (by simp)

example : ∃ p q r, launch ([("A", "1")] ++ ("B", "2") :: ([("C", "3")] ++ ("D", "4") :: [])) = p ++ ("B" ++ "=" ++ "2") ++ q ++ ("D" ++ "=" ++ "4") ++ r :=
  launch_members_order _ _ _ _ _

/-! ## The ambient variables the launch strips -/

/-- A string begins with a prefix, on characters (so that `decide` can see through a literal). -/
def hasPrefix (p n : String) : Bool := p.toList.isPrefixOf n.toList

/-- The claim's `grep -E '^(LUNG_|MOCK_)'`. -/
def matchesPattern (n : String) : Bool := hasPrefix "LUNG_" n || hasPrefix "MOCK_" n

/-- The names the claim removes: the pattern, and not `LUNG_SESSION` while the session switch is on. -/
def keep (session : Bool) (n : String) : Bool := matchesPattern n && !(session && n == "LUNG_SESSION")

/-- Byte order of names (`LC_ALL=C sort`). -/
def byteLe (a b : String) : Bool := decide (a ≤ b)

/-- Byte order is a total preorder: the hypothesis of `SortCore.sortBy_sorted`. -/
theorem byteLe_totalPre : SortCore.TotalPre byteLe where
  trans a b c h1 h2 := by
    simp only [byteLe, decide_eq_true_eq] at *; exact String.le_trans h1 h2
  total a b := by
    simp only [byteLe, Bool.or_eq_true, decide_eq_true_eq]; exact String.le_total a b

/-- **The names to strip**: the kept ones, sorted in byte order. -/
def strip (names : List String) (session : Bool) : List String := SortCore.sortBy byteLe (names.filter (keep session))

/-- `strip` is a permutation of the filtered input. -/
theorem strip_perm (names : List String) (session : Bool) : (strip names session).Perm (names.filter (keep session)) :=
  SortCore.sortBy_perm _ _

/-- `strip` is sorted in byte order. -/
theorem strip_sorted (names : List String) (session : Bool) : (strip names session).Pairwise (fun a b => byteLe a b = true) :=
  SortCore.sortBy_sorted byteLe_totalPre _

/-- **Sound**: a stripped name is an input that matches the pattern, and `LUNG_SESSION` is stripped exactly when it is an input and the switch is off. -/
theorem strip_sound (names : List String) (session : Bool) :
    (∀ n ∈ strip names session, n ∈ names ∧ matchesPattern n = true) ∧
    ("LUNG_SESSION" ∈ strip names session ↔ "LUNG_SESSION" ∈ names ∧ session = false) := by
  have mem : ∀ n, n ∈ strip names session ↔ n ∈ names ∧ keep session n = true := by
    intro n; unfold strip; rw [SortCore.sortBy_mem, List.mem_filter]
  refine ⟨fun n hn => ?_, ?_⟩
  · have h := (mem n).1 hn
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    unfold keep at h2
    exact (Bool.and_eq_true_iff.1 h2).1
  · rw [mem]
    have hm : matchesPattern "LUNG_SESSION" = true := by decide
    cases session <;> simp [keep, hm]

example : strip ["MOCK_B", "HOME", "LUNG_SESSION", "LUNG_A", "LUNGX", "lung_a"] false = ["LUNG_A", "LUNG_SESSION", "MOCK_B"] := by simp [strip, SortCore.sortBy, List.mergeSort, byteLe, keep, matchesPattern, hasPrefix]

example : strip ["MOCK_B", "HOME", "LUNG_SESSION", "LUNG_A"] true = ["LUNG_A", "MOCK_B"] := by simp [strip, SortCore.sortBy, byteLe, keep, matchesPattern, hasPrefix]

example : (strip ["LUNG_SESSION", "LUNG_A"] false).Pairwise (fun a b => byteLe a b = true) := strip_sorted _ _

example : "LUNG_SESSION" ∈ strip ["LUNG_SESSION"] false ↔ "LUNG_SESSION" ∈ ["LUNG_SESSION"] ∧ false = false := (strip_sound _ _).2

/-! ## The harness's seams and the environment -/

/-- What the seams read: the scratch directory, the lung binary, the agent's own members (for the launch string), the foreign project's repo, the read-only paths and the extra PATH
(each as the claim holds it; `none` or the empty string: not given), and the wall in seconds (the agent command's last word). -/
structure Seams where
  /-- The scratch directory (`scratch`). -/
  scratch : String
  /-- The lung binary (`.lung_bin`). -/
  lungBin : String
  /-- The agent's environment members (`aenv`). -/
  members : List (String × String)
  /-- The repository of a foreign project (`repo`), `none` for a project of this tree. -/
  repo : Option String
  /-- The read-only paths (`xro`). -/
  ro : Option String
  /-- The extra PATH (`xpath`). -/
  path : Option String
  /-- The wall, in seconds, as text (`wall_s`). -/
  wall : String

/-- An optional member: present only when its value is given and non-empty. -/
def opt (k : String) : Option String → List (String × String)
  | some v => if v = "" then [] else [(k, v)]
  | none => []

/-- The seams with the launch builder open (the suite's mutant uses one without the tail). -/
def seamsWith (lf : List (String × String) → String) (s : Seams) : List (String × String) :=
  [("TMPDIR", s.scratch ++ "/tmp"), ("LUNG_TASK_JOURNALS", s.scratch ++ "/journals"), ("LUNG_TASK_BIN", s.lungBin),
   ("LUNG_PROVIDER", providerOf s.members), ("LUNG_TASK_LAUNCH", lf s.members), ("LUNG_TASK_OUTCOME", "1"), ("LUNG_TASK_SESSION", "1")]
  ++ opt "LUNG_TASK_REPO" s.repo ++ opt "LUNG_TASK_RO" s.ro ++ opt "LUNG_TASK_PATH" s.path

/-- **The seams** (`setkv`). -/
def seams (s : Seams) : List (String × String) := seamsWith launch s

/-- The environment pairs: a null for each stripped name, in sorted order, then the seams (assigned after, so a seam of the same key wins). -/
def envList (names : List String) (session : Bool) (s : Seams) : List (String × Option String) :=
  (strip names session).map (fun n => (n, none)) ++ (seams s).map (fun kv => (kv.1, some kv.2))

/-- The keys of the seven fixed seams, in order. -/
def fixedKeys : List String :=
  ["TMPDIR", "LUNG_TASK_JOURNALS", "LUNG_TASK_BIN", "LUNG_PROVIDER", "LUNG_TASK_LAUNCH", "LUNG_TASK_OUTCOME", "LUNG_TASK_SESSION"]

/-- The keys of the optional seams that are given, in order. -/
def optKeys (s : Seams) : List String :=
  (opt "LUNG_TASK_REPO" s.repo ++ opt "LUNG_TASK_RO" s.ro ++ opt "LUNG_TASK_PATH" s.path).map Prod.fst

/-- **The order of the seams**: the first seven keys are the fixed ones in the fixed order, and what follows is the optional ones that are given, in the order repo, ro, path. -/
theorem seams_order (s : Seams) :
    ((seams s).map Prod.fst).take 7 = fixedKeys ∧ ((seams s).map Prod.fst).drop 7 = optKeys s := by
  simp [seams, seamsWith, fixedKeys, optKeys]

/-- **The provider follows the model**: the seam `LUNG_PROVIDER` is the provider of the model spec the launch carries, and nothing else decides it. -/
theorem seams_provider (s : Seams) : ("LUNG_PROVIDER", providerOfSpec (modelOfMembers s.members)) ∈ seams s := by
  simp [seams, seamsWith, providerOf]

/-- **An `openrouter:` spec (and a plain id) keeps the old value**: the vectors that held one are what they were. -/
theorem provider_openrouter_spec (spec : String) (h : spec.startsWith "copilot:" = false) : providerOfSpec spec = "openrouter" := by
  unfold providerOfSpec LungSpec.Policy.splitSpec
  by_cases h2 : spec.startsWith "openrouter:" = true <;> simp [h, h2]

/-- **A `copilot:` spec is the Copilot provider**, as the agent core reads it. -/
theorem provider_copilot_spec (spec : String) (h : spec.startsWith "copilot:" = true) : providerOfSpec spec = "github-copilot" := by
  simp [providerOfSpec, LungSpec.Policy.splitSpec, h]

/-- Non-vacuity: the three kinds of spec, on literals. -/
example : providerOfSpec "openrouter:deepseek/x" = "openrouter" ∧ providerOfSpec "deepseek/x" = "openrouter" ∧ providerOfSpec "copilot:claude-x" = "github-copilot" ∧ providerOfSpec "" = "openrouter" := by
  decide +kernel

/-- The last `LUNG_MODEL` member is the model (a route's model after the profile's): on a literal list. -/
example : providerOf [("LUNG_MODEL", "m/x"), ("A", "1"), ("LUNG_MODEL", "copilot:c")] = "github-copilot" ∧ providerOf [("LUNG_MODEL", "copilot:c"), ("LUNG_MODEL", "m/x")] = "openrouter" ∧ providerOf [] = "openrouter" := by
  decide +kernel

/-- **A launched member also receives the login directory** (a login is per host, not per task): a member `LUNG_OAUTH_DIR=<dir>` of the agent's environment is in the launch string, as the path text
the profile named and nothing read from it. -/
theorem launch_oauth_dir (m : List (String × String)) (d : String) (h : ("LUNG_OAUTH_DIR", d) ∈ m) :
    ∃ p q, launch m = p ++ ("LUNG_OAUTH_DIR=" ++ d) ++ q := by
  obtain ⟨p, q, hp⟩ := launch_members m ("LUNG_OAUTH_DIR", d) h
  exact ⟨p, q, hp⟩

example : ∃ p q, launch [("LUNG_OAUTH_DIR", "/o")] = p ++ ("LUNG_OAUTH_DIR=" ++ "/o") ++ q := launch_oauth_dir _ _ (by simp)

/-- A key of an optional member is its own name, and it is there exactly when the value is given and non-empty. -/
theorem opt_keys_mem (k k' : String) (o : Option String) :
    k' ∈ (opt k o).map Prod.fst ↔ k' = k ∧ ∃ v, o = some v ∧ v ≠ "" := by
  cases o with
  | none => simp [opt]
  | some v => by_cases h : v = "" <;> simp [opt, h]

/-- An optional member's keys are none or its own name once. -/
theorem opt_keys_shape (k : String) (o : Option String) : (opt k o).map Prod.fst = [] ∨ (opt k o).map Prod.fst = [k] := by
  cases o with
  | none => simp [opt]
  | some v => by_cases h : v = "" <;> simp [opt, h]

/-- **No seam names the login**: the seams carry no `LUNG_OAUTH_DIR` of their own (it reaches a launched member only through the agent's members, `launch_oauth_dir`), so the harness never sets, overrides or
nulls it by a seam, and none of the seven fixed keys or an optional one is a login key. -/
theorem seams_no_oauth (s : Seams) : "LUNG_OAUTH_DIR" ∉ (seams s).map Prod.fst := by
  have e : (seams s).map Prod.fst = fixedKeys ++ optKeys s := by
    have h := seams_order s
    rw [← h.1, ← h.2, List.take_append_drop]
  rw [e]
  simp only [optKeys, List.mem_append, List.map_append, opt_keys_mem]
  simp [fixedKeys]

/-- **An optional key is present exactly when its value is given and non-empty.** -/
theorem seams_optional (s : Seams) :
    ("LUNG_TASK_REPO" ∈ (seams s).map Prod.fst ↔ ∃ v, s.repo = some v ∧ v ≠ "") ∧
    ("LUNG_TASK_RO" ∈ (seams s).map Prod.fst ↔ ∃ v, s.ro = some v ∧ v ≠ "") ∧
    ("LUNG_TASK_PATH" ∈ (seams s).map Prod.fst ↔ ∃ v, s.path = some v ∧ v ≠ "") := by
  have e : (seams s).map Prod.fst = fixedKeys ++ optKeys s := by
    have h := seams_order s
    rw [← h.1, ← h.2, List.take_append_drop]
  rw [e]
  simp only [optKeys, List.mem_append, List.map_append, opt_keys_mem]
  refine ⟨?_, ?_, ?_⟩ <;> simp [fixedKeys]

example : "LUNG_TASK_REPO" ∈ (seams ⟨"/s", "/b", [], some "/r", none, none, "900"⟩).map Prod.fst := by decide

example : "LUNG_TASK_RO" ∉ (seams ⟨"/s", "/b", [], some "/r", some "", none, "900"⟩).map Prod.fst := by decide

/-- The keys of the seams are distinct. -/
theorem seams_nodup (s : Seams) : ((seams s).map Prod.fst).Nodup := by
  have e : (seams s).map Prod.fst = fixedKeys ++ optKeys s := by
    have h := seams_order s
    rw [← h.1, ← h.2, List.take_append_drop]
  rw [e]
  simp only [optKeys, List.map_append]
  rcases opt_keys_shape "LUNG_TASK_REPO" s.repo with h1 | h1 <;> rcases opt_keys_shape "LUNG_TASK_RO" s.ro with h2 | h2 <;>
    rcases opt_keys_shape "LUNG_TASK_PATH" s.path with h3 | h3 <;> simp [h1, h2, h3, fixedKeys]

/-- **The seam wins**: the value of a seam is what the environment object holds at its key, whatever the ambient names (the nulls come first). -/
theorem seams_last_wins (names : List String) (session : Bool) (s : Seams) (k v : String) (h : (k, v) ∈ seams s) :
    (envObject (envList names session s)).getObjVal? k = .ok (Json.str v) := by
  obtain ⟨pre, post, hs⟩ := List.append_of_mem h
  have hnd := seams_nodup s
  rw [hs] at hnd
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  have hk : k ∉ post.map Prod.fst := hnd.2.1.1
  have hl : envList names session s =
      ((strip names session).map (fun n => (n, none)) ++ pre.map (fun kv => (kv.1, some kv.2))) ++ (k, some v) :: post.map (fun kv => (kv.1, some kv.2)) := by
    simp [envList, hs, List.append_assoc]
  rw [hl]
  have := env_last_wins ((strip names session).map (fun n => (n, none)) ++ pre.map (fun kv => (kv.1, some kv.2))) (post.map (fun kv => (kv.1, some kv.2))) k (some v)
    (by
      intro q hq hqk
      simp only [List.mem_map] at hq
      obtain ⟨kv, hkv, rfl⟩ := hq
      exact hk (List.mem_map.2 ⟨kv, hkv, hqk⟩))
  simpa [envValue] using this

/-- Witness: an ambient `LUNG_TASK_BIN` (stripped to a null first) is overridden by the seam. -/
example : (envObject (envList ["LUNG_TASK_BIN", "HOME"] false ⟨"/s", "/b", [], none, none, none, "900"⟩)).getObjVal? "LUNG_TASK_BIN" = .ok (Json.str "/b") :=
  seams_last_wins _ _ _ _ _ (by simp [seams, seamsWith, opt, launch, launchWith])

/-! ## The agent's command -/

/-- **The agent's command**: `["bash","-c",wrapper,"_",tooldir,wall]`. Its cwd is the tool directory. -/
def agentCommand (tooldir wall : String) : List String := ["bash", "-c", wrapper, "_", tooldir, wall]

/-- The command has six words: bash's `-c` with the wrapper, `_` for `$0`, then the tool directory and the wall as `$1` and `$2`. -/
theorem agentCommand_shape (tooldir wall : String) :
    (agentCommand tooldir wall).length = 6 ∧ (agentCommand tooldir wall).take 4 = ["bash", "-c", wrapper, "_"] ∧
    (agentCommand tooldir wall).drop 4 = [tooldir, wall] := by
  simp [agentCommand]

example : agentCommand "/tools/lung" "900" = ["bash", "-c", wrapper, "_", "/tools/lung", "900"] := rfl

example : (agentCommand "/tools/lung" "900").drop 4 = ["/tools/lung", "900"] := (agentCommand_shape _ _).2.2

end LungSpec.WorkLaunch
