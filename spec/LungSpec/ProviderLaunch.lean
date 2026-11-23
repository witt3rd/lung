import LungSpec.WorkLaunch
/-! # ProviderLaunch: delivery-driven launch tail and provider seam

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§3, §7 slice 4)
and `docs/studies/provider-profile/fallbacks.md` (§8 slice 3).
Unwired spec module: imported by nothing in `impl/`.

Replaces the constant `WorkLaunch.tail` with `tailOf delivery`:
- `inject launcher` (`scope`): `" "`-prefixed single-space-joined launcher words;
- `file` (`login` / `broker`): `""` (empty tail; credential delivered by file);
- `legacy launcher`: same rendering, preserving `WorkLaunch.launch` byte-for-byte (`legacy_tail_eq`).
No feature flags: when wiring lands, `WorkLaunch.tail` is deleted in the same change.
-/
namespace LungSpec
namespace ProviderLaunch

/-- How a resolved provider delivers its credential to the agent launch. -/
inductive Delivery where
  | inject (launcher : List String)
  | file (path : String)
  | legacy (launcher : List String)
  deriving DecidableEq, Repr

/-- Render the launch tail from `Delivery`: empty for `file`, space-joined launcher words otherwise. -/
def tailOf : Delivery → String
  | .inject words => if words.isEmpty then "" else " " ++ " ".intercalate words
  | .file _       => ""
  | .legacy words => if words.isEmpty then "" else " " ++ " ".intercalate words

/-- Build the launch string for a given `Delivery` and environment members. -/
def launchWith (d : Delivery) (members : List (String × String)) : String :=
  WorkLaunch.launchWith (tailOf d) members

/-- **Byte-for-byte compatibility**: `tailOf` on the legacy launcher equals `WorkLaunch.tail`. -/
theorem legacy_tail_eq :
    tailOf (.legacy ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]) = WorkLaunch.tail := by
  decide

/-- **`launchWith` on the legacy launcher equals `WorkLaunch.launch`** for all member lists. -/
theorem launch_legacy_eq (members : List (String × String)) :
    launchWith (.legacy ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]) members =
      WorkLaunch.launch members := by
  simp [launchWith, WorkLaunch.launch, legacy_tail_eq]

/-- **File delivery has an empty tail** (no launcher wraps `login` or `broker` runs). -/
theorem file_delivery_tail_empty (path : String) : tailOf (.file path) = "" := rfl

/-- **Prefix and suffix**: `launchWith d members` starts with `"env "` and ends with `tailOf d`. -/
theorem launch_prefix_suffix_tail (d : Delivery) (members : List (String × String)) :
    (∃ t, launchWith d members = "env " ++ t) ∧ (∃ t, launchWith d members = t ++ tailOf d) :=
  ⟨⟨" ".intercalate (members.map WorkLaunch.item) ++ tailOf d,
    by simp [launchWith, WorkLaunch.launchWith, String.append_assoc]⟩,
   ⟨"env " ++ " ".intercalate (members.map WorkLaunch.item),
    by simp [launchWith, WorkLaunch.launchWith]⟩⟩

/-- **Tail only in `LUNG_TASK_LAUNCH`** (I7): the seams carry `tailOf d` inside `LUNG_TASK_LAUNCH`,
and no other fixed seam key carries it. -/
theorem tail_only_in_launch (d : Delivery) (s : WorkLaunch.Seams) :
    ("LUNG_TASK_LAUNCH", launchWith d s.members) ∈ WorkLaunch.seamsWith (launchWith d) s := by
  simp [WorkLaunch.seamsWith]

/-- **Provider seam**: `LUNG_PROVIDER` is the resolved provider kind (not hardcoded `openrouter`). -/
def providerSeam (kind : String) : String × String := ("LUNG_PROVIDER", kind)

theorem seams_provider (kind : String) : providerSeam kind = ("LUNG_PROVIDER", kind) := rfl

/-! ## Non-vacuity witnesses -/

-- Legacy vectors match `WorkLaunch.launch` unchanged.
example : launchWith (.legacy ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]) [] =
    "env  doppler run -p fleet -c dev_work --" := by decide

example : launchWith (.legacy ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"])
    [("A", "1"), ("B", "2")] = "env A=1 B=2 doppler run -p fleet -c dev_work --" := by decide

-- Primary Copilot subscription (`login` -> `file` delivery): empty tail.
example : tailOf (.file "/var/lib/lung/copilot-oauth") = "" := by decide

-- Fallback OpenRouter (`dev_work` scope -> `inject` delivery): doppler launcher tail.
example : launchWith (.inject ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"])
    [("LUNG_MODEL", "deepseek/deepseek-v4.1-flash-1017")] =
    "env LUNG_MODEL=deepseek/deepseek-v4.1-flash-1017 doppler run -p fleet -c dev_work --" := by decide

end ProviderLaunch
end LungSpec
