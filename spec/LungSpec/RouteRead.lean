import LeanJson.Compat
import LungSpec.CliPlan
import LungSpec.RouteRun
import LungSpec.JudgeRun
import LungSpec.JudgeRead
/-! # LungSpec.RouteRead: what `lung-agent route` decides around its one call, as pure functions (decision 0043, slice 5)

`Lung.Route` (the router's interpreter) reads the item file and the host profile, posts the request and prints. Everything it
DECIDED is here, as total functions of typed data, so that the interpreter only moves bytes:

* **The files read as objects** (`objectOfText`): a text that is not a JSON object (a broken file, a list, a number) is `none`.
* **The item stage** (`itemStage`): the file's text (or its absence) to the state the questions are asked about and the item's
  explicit fields, or the refusal (exit 2, one line on stderr, nothing on stdout) with the words the command always used.
* **Where the profile is** (`profilePath`): `LUNG_HOST_PROFILE`, else `$LUNG_HOME/host.json`, else `$HOME/.lung/host.json`.
* **The host stage** (`hostStage`): the profile's text to the host's configuration, or the refusal.
* **The usage refusal** (`usage`): a silence deadline the substrate cannot hold.
* **The request** (`askBody`): the bytes posted, and NO request at all when there is no key (the judgement then fails closed).
* **The reply read back** (`replyOf`, `answersOfReply`; the text is read by `JudgeRead.replyOf`, the one call's): a reply that is not JSON, or no reply at all, is the fail-closed answers.
* **The command's output** (`finish`): the routed line on stdout with exit 0 (`CliPlan.routeSay`), or the refusal.

Proved, each beside a non-vacuity witness: `objectOf_obj`, `refusal_exit`, `itemStageOf_error`, `itemStageOf_ok`, `itemStage_unreadable`,
`profilePath_explicit`, `profilePath_lung_home`, `profilePath_home`, `hostStageOf_error`, `hostStageOf_ok`, `hostStage_unreadable`,
`askBody_no_key`, `askBody_key`, `replyOf_error`, `replyOf_ok`, `answersOfReply_none`, `answersOfReply_some`, `finish_routed`, `finish_refused`.

Not proved: that the interpreter reads what these functions are given (`scripts/test_route.sh` runs the binary against a mock
endpoint), and that `Json.parse` accepts exactly JSON. -/
namespace LungSpec.RouteRead
open LeanJson.Compat

/-! ## Objects read from a file -/

/-- A parsed text as an object: `none` when it did not parse or is not a JSON object (a list, a number). -/
def objectOf (r : Except String Json) : Option Json :=
  match r with
  | .ok j@(.obj _) => some j
  | _ => none

/-- The JSON of a text, or `none` when it is not a JSON object (a broken file, a list, a number). -/
def objectOfText (text : String) : Option Json := objectOf (Json.parse text)

/-- **What is read is an object**: a `some` is a JSON object, never another shape. -/
theorem objectOf_obj {r : Except String Json} {j : Json} (h : objectOf r = some j) : ∃ kvs, j = Json.obj kvs := by
  unfold objectOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · exact absurd h (by simp)

/-- **Non-vacuity**: an object reads as itself, and a list, a number and a parse error read as none. -/
example (kvs : _) : objectOf (.ok (Json.obj kvs)) = some (Json.obj kvs) := rfl

example : objectOf (.ok (Json.arr #[])) = none ∧ objectOf (.ok (Json.num 3)) = none ∧ objectOf (.error "x") = none :=
  ⟨rfl, rfl, rfl⟩

/-! ## The refusal -/

/-- **A refusal**: one line on stderr, nothing on stdout, exit 2 (`pool/claim` reads the code as typed data). -/
def refusal (why : String) : CliPlan.Output := { err := [why], exit := 2 }

/-- **A refusal names its line and exits 2**, and prints nothing on stdout. -/
theorem refusal_exit (why : String) : (refusal why).exit = 2 ∧ (refusal why).out = [] ∧ (refusal why).err = [why] := ⟨rfl, rfl, rfl⟩

/-- **The usage** the command prints when `LUNG_JUDGE_TIMEOUT_MS` does not fit the substrate's word. -/
def usage : CliPlan.Output := refusal "usage: lung-agent route ITEM-JSON-FILE"

/-! ## The item -/

/-- **The item stage on the parsed file**: the item as an object (`none`: not an object) to the state the questions are asked
about and the item's explicit fields; or the refusal, in the command's own words. -/
def itemStageOf (file : String) (obj : Option Json) : Except CliPlan.Output (Json × Route.Explicit) :=
  match obj with
  | none => .error (refusal s!"route: {file} is not a JSON object")
  | some item =>
    match RouteRun.stateOfItem item with
    | .error why => .error (refusal s!"route: {why}")
    | .ok st =>
      match RouteRun.explicitOf item with
      | .error why => .error (refusal s!"route: {why}")
      | .ok e => .ok (st, e)

/-- **The item stage**: the item file's text (`none` when it cannot be read) to the state and the explicit fields, or the refusal. -/
def itemStage (file : String) (text : Option String) : Except CliPlan.Output (Json × Route.Explicit) :=
  match text with
  | none => .error (refusal s!"route: {file} cannot be read")
  | some t => itemStageOf file (objectOfText t)

/-- **Every refusal of the item stage is a refusal** (exit 2, one line, nothing routed). -/
theorem itemStageOf_error {f : String} {j : Option Json} {o : CliPlan.Output} (h : itemStageOf f j = .error o) :
    ∃ w, o = refusal w := by
  unfold itemStageOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact absurd h (by simp)

/-- **What the stage hands on is the spec's own**: an `ok` is the state of the item and its explicit fields, read from an object. -/
theorem itemStageOf_ok {f : String} {j : Option Json} {st : Json} {e : Route.Explicit} (h : itemStageOf f j = .ok (st, e)) :
    ∃ item, j = some item ∧ RouteRun.stateOfItem item = .ok st ∧ RouteRun.explicitOf item = .ok e := by
  unfold itemStageOf at h
  split at h
  · exact absurd h (by simp)
  · next item =>
    split at h
    · exact absurd h (by simp)
    · next st' hs =>
      split at h
      · exact absurd h (by simp)
      · next e' he =>
        cases h
        exact ⟨item, rfl, hs, he⟩

/-- **An unreadable file is the refusal that says so.** -/
theorem itemStage_unreadable (f : String) : itemStage f none = .error (refusal s!"route: {f} cannot be read") := rfl

/-- **Non-vacuity**: not an object is refused; an item naming both fields and holding an intent gives its state and them. -/
example : itemStageOf "i.json" none = .error (refusal "route: i.json is not a JSON object") := rfl

example : itemStageOf "i.json" (some RouteRun.wItem) =
    .ok (RouteRun.stateOf "delete the unused import WORK DISCIPLINE: read every file", ⟨some .fast, some .high⟩) := by
  unfold itemStageOf
  dsimp only
  rw [RouteRun.stateOfItem_witness.1, RouteRun.explicitOf_witness.2.2.1]

/-! ## The host -/

/-- **Where the host's profile is**: the profile variable when set, else `host.json` under `LUNG_HOME`, else under
`$HOME/.lung` (an unset `HOME` is `.`). -/
def profilePath (profile lungHome homeEnv : Option String) : String :=
  profile.getD (lungHome.getD (homeEnv.getD "." ++ "/.lung") ++ "/host.json")

/-- **The profile variable wins.** -/
theorem profilePath_explicit (p : String) (a b : Option String) : profilePath (some p) a b = p := rfl

/-- **Without it, `LUNG_HOME` holds `host.json`.** -/
theorem profilePath_lung_home (h : String) (b : Option String) : profilePath none (some h) b = h ++ "/host.json" := rfl

/-- **Without both, `$HOME/.lung/host.json`.** -/
theorem profilePath_home (h : String) : profilePath none none (some h) = h ++ "/.lung" ++ "/host.json" := by
  simp [profilePath, String.append_assoc]

example : profilePath none none none = "./.lung/host.json" := by decide +kernel

/-- **The host stage on the parsed file**: the profile as an object (`none`: not an object) to the host's configuration, or the refusal. -/
def hostStageOf (path : String) (obj : Option Json) : Except CliPlan.Output RouteRun.HostConfig :=
  match obj with
  | none => .error (refusal s!"route: the host profile {path} is not a JSON object")
  | some prof =>
    match RouteRun.hostOf prof with
    | none => .error (refusal s!"route: the host profile {path} spells no classes registry, or its route_default_class / route_default_level is not a value of its ladder")
    | some host => .ok host

/-- **The host stage**: the profile's text (`none` when unreadable) to the host's configuration, or the refusal. -/
def hostStage (path : String) (text : Option String) : Except CliPlan.Output RouteRun.HostConfig :=
  match text with
  | none => .error (refusal s!"route: the host profile {path} cannot be read (it holds the classes registry)")
  | some t => hostStageOf path (objectOfText t)

/-- **Every refusal of the host stage is a refusal.** -/
theorem hostStageOf_error {p : String} {j : Option Json} {o : CliPlan.Output} (h : hostStageOf p j = .error o) :
    ∃ w, o = refusal w := by
  unfold hostStageOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · exact absurd h (by simp)

/-- **A host the stage hands on is the spec's `hostOf` of an object.** -/
theorem hostStageOf_ok {p : String} {j : Option Json} {host : RouteRun.HostConfig} (h : hostStageOf p j = .ok host) :
    ∃ prof, j = some prof ∧ RouteRun.hostOf prof = some host := by
  unfold hostStageOf at h
  split at h
  · exact absurd h (by simp)
  · next prof =>
    split at h
    · exact absurd h (by simp)
    · next host' hh =>
      cases h
      exact ⟨prof, rfl, hh⟩

/-- **An unreadable profile is the refusal that says so.** -/
theorem hostStage_unreadable (p : String) :
    hostStage p none = .error (refusal s!"route: the host profile {p} cannot be read (it holds the classes registry)") := rfl

/-- **Non-vacuity**: a profile that spells the registry is a host; one that is not an object is refused. -/
example : hostStageOf "h.json" none = .error (refusal "route: the host profile h.json is not a JSON object") := rfl

example : hostStageOf "h.json" (some RouteRun.wProfile) = .ok RouteRun.wHost := by
  unfold hostStageOf
  dsimp only
  rw [RouteRun.hostOf_witness]
  rfl

/-! ## The call -/

/-- **The bytes posted**: the two questions about the state, as the judge's request; and `none` when there is no key, so that
nothing is asked and the judgement fails closed (decision 0026). -/
def askBody (key model : String) (state : Json) : Option String :=
  if key = "" then none
  else some (JudgeRun.requestBody (JudgeRun.requestOf model state RouteRun.questions))

/-- **No key, nothing asked.** -/
theorem askBody_no_key (model : String) (state : Json) : askBody "" model state = none := by
  simp [askBody]

/-- **With a key, the request is the router's own**: the model, the state unchanged and the two questions. -/
theorem askBody_key {key : String} (hk : key ≠ "") (model : String) (state : Json) :
    askBody key model state = some (JudgeRun.requestBody (JudgeRun.requestOf model state RouteRun.questions)) := by
  simp [askBody, hk]

example : (askBody "k" "m" (Json.mkObj [])).isSome = true := by simp [askBody]

/-- **A reply read back**: its JSON, or `none` when the body is not JSON. -/
def replyOf (r : Except String Json) : Option Json :=
  match r with
  | .ok j => some j
  | .error _ => none

/-- **A body that did not parse is no reply.** -/
theorem replyOf_error (e : String) : replyOf (.error e) = none := rfl

/-- **A body that parsed is the reply, unchanged.** -/
theorem replyOf_ok (j : Json) : replyOf (.ok j) = some j := rfl

/-- **The answers of a call**: the reply decoded when there was one, and the fail-closed answers (the empty object, which
the wire refuses: both fields `none`, so both take the host's configured default) when there was none. -/
def answersOfReply (reply : Option Json) : Route.Answers :=
  match reply with
  | some r => RouteRun.answersOf r
  | none => RouteRun.answersOf (Json.mkObj [])

/-- **No reply is a failed judgement**: both answers `none`. -/
theorem answersOfReply_none : answersOfReply none = ⟨none, none⟩ := by decide +kernel

/-- **A reply is decoded by the spec's `answersOf`.** -/
theorem answersOfReply_some (r : Json) : answersOfReply (some r) = RouteRun.answersOf r := rfl

example : answersOfReply (some (Json.mkObj [])) = ⟨none, none⟩ := by decide +kernel

/-! ## The command's output -/

/-- **What the command prints**: the routed line (stdout, exit 0), or the refusal naming the reason. -/
def finish (host : RouteRun.HostConfig) (e : Route.Explicit) (a : Route.Answers) : CliPlan.Output :=
  match RouteRun.route host e a with
  | .routed _ d r => CliPlan.routeSay d r
  | .refused why => refusal s!"route: {why}"

/-- **A routing is the one line, exit 0.** -/
theorem finish_routed {host : RouteRun.HostConfig} {e : Route.Explicit} {a : Route.Answers} {c : Route.Class}
    {d : Route.Decision} {r : Route.Route} (h : RouteRun.route host e a = .routed c d r) :
    finish host e a = CliPlan.routeSay d r := by
  unfold finish
  rw [h]

/-- **No route is a refusal naming why.** -/
theorem finish_refused {host : RouteRun.HostConfig} {e : Route.Explicit} {a : Route.Answers} {why : String}
    (h : RouteRun.route host e a = .refused why) : finish host e a = refusal s!"route: {why}" := by
  unfold finish
  rw [h]

/-- **Non-vacuity**: the host of the witness profile routes an item naming both fields, and refuses a frontier at a host that
spells `everyday` only. -/
example : (finish RouteRun.wHost ⟨some .fast, some .high⟩ RouteRun.wAnswersR).exit = 0 := by
  unfold finish
  rw [show RouteRun.route RouteRun.wHost ⟨some .fast, some .high⟩ RouteRun.wAnswersR = _ from RouteRun.route_item_witness]
  rfl

example : finish RouteRun.wHost ⟨none, none⟩ ⟨some [10, 20, 70], some [10, 20, 30, 940]⟩
    = refusal "route: the host's classes object serves no high at or above frontier" := by decide +kernel

/-! ## Effectful orchestration -/

/-- **Resolve the host profile path from environment ports.** -/
def profilePathM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m String := do
  pure (profilePath (← getEnv "LUNG_HOST_PROFILE") (← getEnv "LUNG_HOME") (← getEnv "HOME"))

/-- When `LUNG_HOST_PROFILE` is set, `profilePathM` returns it without needing `LUNG_HOME` or `HOME`. -/
theorem profilePathM_explicit {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : String) (other : Option String) :
    profilePathM (m := m) (fun n => if n = "LUNG_HOST_PROFILE" then pure (some p) else pure other) =
      pure p := by
  simp [profilePathM, profilePath_explicit]

/-- **Orchestrate `lung-agent route ITEM-JSON-FILE` over effect ports.**
Reads the item file, refuses with `itemStage` on error, resolves and reads the host profile, refuses with `hostStage` on
error, loads the judge config and refuses with `usage` if the deadline overflows `UInt32`; otherwise sends the request (or
none when there is no key) and emits `finish`. -/
def runM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (readConfig : m JudgeRead.Config)
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile : String) : m UInt32 := do
  let itemText ← readText itemFile
  match itemStage itemFile itemText with
  | .error o => emit o
  | .ok (state, explicit) =>
    let profPath ← profilePathM getEnv
    let profText ← readText profPath
    match hostStage profPath profText with
    | .error o => emit o
    | .ok host =>
      let cfg ← readConfig
      let some bound := cfg.deadline
        | emit usage
      let reply ← send cfg.url cfg.key bound (askBody cfg.key cfg.model state)
      emit (finish host explicit (answersOfReply reply))

/-- An unreadable item file refuses with `itemStage itemFile none` without reading config or calling the judge. -/
theorem runM_unreadable_item {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readConfig : m JudgeRead.Config)
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile : String) :
    runM getEnv (fun _ => pure none) readConfig send emit itemFile =
      emit (refusal s!"route: {itemFile} cannot be read") := by
  simp [runM, itemStage_unreadable]

/-- A readable item that fails `itemStage` emits that refusal without reading the host profile or calling the judge. -/
theorem runM_bad_item {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (readConfig : m JudgeRead.Config)
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile text : String) (o : CliPlan.Output)
    (hr : readText itemFile = pure (some text))
    (hs : itemStage itemFile (some text) = .error o) :
    runM getEnv readText readConfig send emit itemFile = emit o := by
  simp [runM, hr, hs]

/-- When `itemStage` succeeds but the host profile cannot be read, `runM` emits the unreadable-profile refusal without reading config or calling the judge. -/
theorem runM_unreadable_host {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (readConfig : m JudgeRead.Config)
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile itemText profPath : String) (state : Json) (explicit : Route.Explicit)
    (hi : readText itemFile = pure (some itemText))
    (hs : itemStage itemFile (some itemText) = .ok (state, explicit))
    (hp : profilePathM getEnv = pure profPath)
    (hpt : readText profPath = pure none) :
    runM getEnv readText readConfig send emit itemFile =
      emit (refusal s!"route: the host profile {profPath} cannot be read (it holds the classes registry)") := by
  simp [runM, hi, hs, hp, hpt, hostStage_unreadable]

/-- When the configured deadline does not fit in `UInt32`, `runM` emits `usage` without calling `send`. -/
theorem runM_bad_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile itemText profPath profText : String)
    (state : Json) (explicit : Route.Explicit) (host : RouteRun.HostConfig)
    (cfg : JudgeRead.Config)
    (hi : readText itemFile = pure (some itemText))
    (hs : itemStage itemFile (some itemText) = .ok (state, explicit))
    (hp : profilePathM getEnv = pure profPath)
    (hpt : readText profPath = pure (some profText))
    (hh : hostStage profPath (some profText) = .ok host)
    (hd : cfg.deadline = none) :
    runM getEnv readText (pure cfg) send emit itemFile = emit usage := by
  simp [runM, hi, hs, hp, hpt, hh, hd]

/-- With no API key, `runM` sends `none` and finishes with fail-closed `answersOfReply` (the host's configured defaults). -/
theorem runM_no_key {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (send : String → String → UInt32 → Option String → m (Option Json))
    (emit : CliPlan.Output → m UInt32)
    (itemFile itemText profPath profText : String)
    (state : Json) (explicit : Route.Explicit) (host : RouteRun.HostConfig)
    (cfg : JudgeRead.Config) (bound : UInt32)
    (hi : readText itemFile = pure (some itemText))
    (hs : itemStage itemFile (some itemText) = .ok (state, explicit))
    (hp : profilePathM getEnv = pure profPath)
    (hpt : readText profPath = pure (some profText))
    (hh : hostStage profPath (some profText) = .ok host)
    (hd : cfg.deadline = some bound)
    (hk : cfg.key = "") :
    runM getEnv readText (pure cfg) send emit itemFile = (do
      let reply ← send cfg.url "" bound none
      emit (finish host explicit (answersOfReply reply))) := by
  simp [runM, hi, hs, hp, hpt, hh, hd, hk, askBody_no_key]

/-- Non-vacuity witnesses in `Id`. -/
example : Id.run (profilePathM (m := Id) (fun n => if n = "LUNG_HOST_PROFILE" then some "/p.json" else none)) =
    "/p.json" := rfl

example : Id.run (runM (m := Id) (fun _ => none) (fun _ => none)
    (pure ⟨JudgeRead.defaultModel, JudgeRead.defaultUrl, "", JudgeRead.defaultTimeoutMs⟩)
    (fun _ _ _ _ => none) (fun o => o.exit.toUInt32) "missing.json") = 2 := rfl

end LungSpec.RouteRead
