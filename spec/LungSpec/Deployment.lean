import LeanJson.Compat
/-! # LungSpec.Deployment: a deployment is a typed binding of the product's ports to adapters, with secrets only by name

Decision 0056 (one product, many deployments) and 0007 section 11 (everything outside the core is a port): lung names no backend. What a run uses for its queue, its state, its sinks, its model, its executor and the rest is the
operator's DATA: a DEPLOYMENT binds each port of the product to ONE adapter and that adapter's configuration. Nothing here names a provider, a vendor, a host or an organisation: an adapter is identified by a string its author
chooses (`Adapter.id`), and the operator's registry (`reg`) says which adapters exist, for which port, at which version of the port's contract, and which configuration keys each one declares, each marked secret or not.

* **The ports** are `Port`: the twelve of 0056 (`queue`, `state`, `eventSink`, `viewFeed`, `alert`, `gateway`, `secrets`, `executor`, `model`, `tools`, `memory`, `journalStore`) and two the code already has and 0056's list lacked, both named
  in the table of 0007 section 11: `signer` (the journal's head is signed: `Lung.Jnl`, `JournalSig`) and `clock` (the clock port of the dispatcher and the breaker: `Lung.Clock`, `DispatchRunRead`).
* **Required and optional**: every port is required EXCEPT `viewFeed` (a read-only fan-out of views: a deployment with no viewer has nothing to feed) and `gateway` (a channel to people: a headless deployment has none). Every other port
  is bound even when the adapter does nothing (a `none` memory adapter, a local file store): the zero-infrastructure deployment is a binding too, so that no port is silently absent. At most one adapter per port, always.
* **A secret is never a literal** (`Value`): a configuration value is `plain` JSON, or `secretRef name`, the NAME of a secret in the operator's secret store (the `secrets` port resolves it at run time). The adapter's own declaration
  decides which keys are secret (`ConfigKey.secret`); there is no guess by the shape of a string. `validate` refuses a `plain` value under a key the adapter declares secret, so no secret is ever written into a deployment file.
* **`decode`** reads the deployment's JSON (`{"id": ..., "bindings": [{"port": ..., "adapter": ..., "config": {key: value}}]}`; a value `{"secret": NAME}` and nothing else is a `secretRef`, any other JSON is `plain`) and refuses, typed
  and naming the port or key: a missing or mistyped field, an unknown port, a binding of one port twice. **`validate`** judges a deployment against the registry: each required port bound exactly once, each binding's adapter in the
  registry and for that port, no key twice, no key the adapter does not declare, every declared key present, every declared secret key a `secretRef`. **`secretNames`** lists the secret names the deployment refers to: what the operator
  must provide (a name used twice is listed twice).

**Unwired**: no `impl/` module imports this file. Pure: no I/O.

Proved, each beside a non-vacuity witness: `validate_complete_ports` (an accepted deployment binds every required port, once), `validate_no_plain_secret` (no `plain` value under a key the adapter declares secret),
`validate_adapter_matches_port` (every binding's adapter is in the registry and for the binding's port), `validate_refuses_missing_key`, `validate_refuses_double_binding`, `validate_refuses_unknown_adapter`,
`secretNames_complete` (every `secretRef` of an accepted deployment is listed) and `decode_refuses_unknown_port` (the refusal names the port). -/
namespace LungSpec.Deployment
open LeanJson.Compat

/-- The ports of the product. Everything outside the core is one of these. -/
inductive Port where
  | queue | state | eventSink | viewFeed | alert | gateway | secrets | executor | model | tools | memory | journalStore
  | signer | clock
  deriving DecidableEq, Repr

/-- Every port, once. -/
def Port.all : List Port :=
  [.queue, .state, .eventSink, .viewFeed, .alert, .gateway, .secrets, .executor, .model, .tools, .memory, .journalStore, .signer, .clock]

/-- The name a deployment file gives a port. -/
def Port.name : Port → String
  | .queue => "queue" | .state => "state" | .eventSink => "eventSink" | .viewFeed => "viewFeed" | .alert => "alert"
  | .gateway => "gateway" | .secrets => "secrets" | .executor => "executor" | .model => "model" | .tools => "tools"
  | .memory => "memory" | .journalStore => "journalStore" | .signer => "signer" | .clock => "clock"

/-- The port a name stands for, if any. -/
def Port.ofName (s : String) : Option Port := Port.all.find? (fun p => p.name == s)

/-- A port a deployment may leave unbound: the view feed (no viewer, nothing to feed) and the gateway (a headless deployment has no channel to people). -/
def Port.isOptional : Port → Bool
  | .viewFeed => true
  | .gateway => true
  | _ => false

/-- **The ports a deployment must bind**: all but the optional ones. -/
def required : List Port := Port.all.filter (fun p => !p.isOptional)

theorem mem_all (p : Port) : p ∈ Port.all := by
  cases p <;> simp [Port.all]

theorem mem_required (p : Port) : p ∈ required ↔ p.isOptional = false := by
  simp [required, mem_all]

/-- A configuration key an adapter declares, and whether its value is a secret. -/
structure ConfigKey where
  name : String
  secret : Bool
  deriving DecidableEq, Repr

/-- An adapter as the registry lists it: its id (chosen by its author), the port it is for, the version of that port's contract it conforms to, and the keys of its configuration. -/
structure Adapter where
  id : String
  port : Port
  contract : Nat
  keys : List ConfigKey
  deriving DecidableEq, Repr

/-- A configuration value: plain JSON, or the NAME of a secret in the operator's secret store. A secret is never a literal. -/
inductive Value where
  | plain (j : Json)
  | secretRef (name : String)

instance : Repr Value where
  reprPrec v _ := match v with
    | .plain j => "plain " ++ j.compress
    | .secretRef n => "secretRef " ++ n

def Value.isRef : Value → Bool
  | .plain _ => false
  | .secretRef _ => true

/-- One port bound to one adapter, with its configuration. -/
structure Binding where
  port : Port
  adapter : String
  config : List (String × Value)

structure Deployment where
  id : String
  bindings : List Binding

/-- Why a deployment is refused; each names the port or the key. -/
inductive Refusal where
  | missing (field : String)
  | wrongType (field : String)
  | unknownPort (name : String)
  | doubleBinding (port : Port)
  | missingPort (port : Port)
  | unknownAdapter (port : Port) (adapter : String)
  | adapterForOtherPort (adapter : String) (port : Port)
  | missingKey (port : Port) (key : String)
  | plainSecret (port : Port) (key : String)
  | undeclaredKey (port : Port) (key : String)
  | duplicateKey (port : Port) (key : String)
  deriving DecidableEq, Repr

/-! ## Reading the file -/

def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def strField (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v =>
    match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType k)

/-- A value: exactly `{"secret": NAME}` is a reference; an object with a `secret` key and anything else is refused (it is neither); any other JSON is plain. -/
def decodeValue (key : String) (v : Json) : Except Refusal Value :=
  match v with
  | .obj m =>
    match m.toList with
    | [("secret", Json.str n)] => .ok (.secretRef n)
    | l => if l.any (fun kv => kv.1 == "secret") then .error (.wrongType key) else .ok (.plain v)
  | _ => .ok (.plain v)

def decodeEntries (pn : String) : List (String × Json) → Except Refusal (List (String × Value))
  | [] => .ok []
  | (k, v) :: rest =>
    match decodeValue s!"{pn}.{k}" v with
    | .error r => .error r
    | .ok x =>
      match decodeEntries pn rest with
      | .error r => .error r
      | .ok xs => .ok ((k, x) :: xs)

/-- The `config` object of a binding: absent is empty; present and not an object is refused. -/
def decodeConfig (pn : String) (j : Json) : Except Refusal (List (String × Value)) :=
  match fieldOf j "config" with
  | none => .ok []
  | some (.obj m) => decodeEntries pn m.toList
  | some _ => .error (.wrongType s!"{pn}.config")

/-- One binding: its port (an unknown one is refused, naming it), its adapter, its configuration. -/
def decodeBinding (j : Json) : Except Refusal Binding :=
  match strField j "port" with
  | .error r => .error r
  | .ok pn =>
    match Port.ofName pn with
    | none => .error (.unknownPort pn)
    | some p =>
      match strField j "adapter" with
      | .error r => .error r
      | .ok a =>
        match decodeConfig pn j with
        | .error r => .error r
        | .ok c => .ok { port := p, adapter := a, config := c }

def decodeBindings : List Json → Except Refusal (List Binding)
  | [] => .ok []
  | j :: rest =>
    match decodeBinding j with
    | .error r => .error r
    | .ok b =>
      match decodeBindings rest with
      | .error r => .error r
      | .ok bs => .ok (b :: bs)

/-- The first port a list of bindings binds a second time. -/
def dupPort : List Binding → Option Port
  | [] => none
  | b :: rest => if rest.any (fun c => decide (c.port = b.port)) then some b.port else dupPort rest

/-- **Decode a deployment**: the typed refusal names the port or the field. -/
def decode (j : Json) : Except Refusal Deployment :=
  match strField j "id" with
  | .error r => .error r
  | .ok id =>
    match fieldOf j "bindings" with
    | none => .error (.missing "bindings")
    | some bj =>
      match bj.getArr? with
      | .error _ => .error (.wrongType "bindings")
      | .ok arr =>
        match decodeBindings arr.toList with
        | .error r => .error r
        | .ok bs =>
          match dupPort bs with
          | some p => .error (.doubleBinding p)
          | none => .ok { id, bindings := bs }

/-! ## Validation against the registry -/

/-- How many bindings are for the port. -/
def countOf (bs : List Binding) (p : Port) : Nat := bs.countP (fun b => decide (b.port = p))

/-- A port is bound at most once, and exactly once when it is required. -/
def checkPort (bs : List Binding) (p : Port) : Except Refusal Unit :=
  if 1 < countOf bs p then .error (.doubleBinding p)
  else if countOf bs p = 0 ∧ p.isOptional = false then .error (.missingPort p)
  else .ok ()

def checkPorts (bs : List Binding) : List Port → Except Refusal Unit
  | [] => .ok ()
  | p :: ps =>
    match checkPort bs p with
    | .error r => .error r
    | .ok _ => checkPorts bs ps

/-- The first key a configuration gives twice. -/
def firstDup : List (String × Value) → Option String
  | [] => none
  | (k, _) :: rest => if rest.any (fun kv => kv.1 == k) then some k else firstDup rest

/-- Every key of the configuration is declared by the adapter. -/
def checkDeclared (port : Port) (keys : List ConfigKey) : List (String × Value) → Except Refusal Unit
  | [] => .ok ()
  | (k, _) :: rest => if keys.any (fun d => d.name == k) then checkDeclared port keys rest else .error (.undeclaredKey port k)

/-- Every declared key is present, and every entry under a declared secret key is a `secretRef` (the adapter's declaration decides; the value's shape never does). -/
def checkKeys (port : Port) (config : List (String × Value)) : List ConfigKey → Except Refusal Unit
  | [] => .ok ()
  | k :: ks =>
    if config.any (fun kv => kv.1 == k.name) then
      if k.secret && !(config.all (fun kv => kv.1 != k.name || kv.2.isRef)) then .error (.plainSecret port k.name)
      else checkKeys port config ks
    else .error (.missingKey port k.name)

def checkConfig (port : Port) (keys : List ConfigKey) (config : List (String × Value)) : Except Refusal Unit :=
  match firstDup config with
  | some k => .error (.duplicateKey port k)
  | none =>
    match checkDeclared port keys config with
    | .error r => .error r
    | .ok _ => checkKeys port config keys

/-- The adapter of a binding: the first of the registry with its id AND for its port. -/
def findAdapter (reg : List Adapter) (b : Binding) : Option Adapter :=
  reg.find? (fun a => decide (a.id = b.adapter ∧ a.port = b.port))

def checkBinding (reg : List Adapter) (b : Binding) : Except Refusal Unit :=
  match findAdapter reg b with
  | none =>
    if reg.any (fun a => decide (a.id = b.adapter)) then .error (.adapterForOtherPort b.adapter b.port)
    else .error (.unknownAdapter b.port b.adapter)
  | some a => checkConfig b.port a.keys b.config

def checkBindings (reg : List Adapter) : List Binding → Except Refusal Unit
  | [] => .ok ()
  | b :: bs =>
    match checkBinding reg b with
    | .error r => .error r
    | .ok _ => checkBindings reg bs

/-- **Validate a deployment against the registry of adapters.** -/
def validate (reg : List Adapter) (d : Deployment) : Except Refusal Unit :=
  match checkPorts d.bindings Port.all with
  | .error r => .error r
  | .ok _ => checkBindings reg d.bindings

/-- **Every secret name the deployment refers to**: what the operator must provide. -/
def secretNames (d : Deployment) : List String :=
  d.bindings.flatMap (fun b => b.config.filterMap (fun kv => match kv.2 with | .secretRef n => some n | .plain _ => none))

/-! ## What an accepted deployment is -/

theorem checkPort_ok (bs : List Binding) (p : Port) (h : checkPort bs p = .ok ()) :
    countOf bs p ≤ 1 ∧ (p.isOptional = false → countOf bs p = 1) := by
  by_cases h1 : 1 < countOf bs p
  · simp [checkPort, h1] at h
  · by_cases h2 : countOf bs p = 0 ∧ p.isOptional = false
    · simp [checkPort, h2] at h
    · refine ⟨by omega, fun ho => ?_⟩
      have : countOf bs p ≠ 0 := fun h0 => h2 ⟨h0, ho⟩
      omega

theorem checkPorts_ok (bs : List Binding) (ps : List Port) (h : checkPorts bs ps = .ok ()) : ∀ p ∈ ps, checkPort bs p = .ok () := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q qs ih =>
    intro p hp
    unfold checkPorts at h
    cases hq : checkPort bs q with
    | error r => rw [hq] at h; simp at h
    | ok u =>
      rw [hq] at h
      simp only at h
      rcases List.mem_cons.1 hp with rfl | hp'
      · rw [hq]
      · exact ih h p hp'

theorem checkBindings_ok (reg : List Adapter) (bs : List Binding) (h : checkBindings reg bs = .ok ()) : ∀ b ∈ bs, checkBinding reg b = .ok () := by
  induction bs with
  | nil => intro b hb; simp at hb
  | cons c cs ih =>
    intro b hb
    unfold checkBindings at h
    cases hc : checkBinding reg c with
    | error r => rw [hc] at h; simp at h
    | ok u =>
      rw [hc] at h
      simp only at h
      rcases List.mem_cons.1 hb with rfl | hb'
      · rw [hc]
      · exact ih h b hb'

theorem validate_ok (reg : List Adapter) (d : Deployment) (h : validate reg d = .ok ()) :
    checkPorts d.bindings Port.all = .ok () ∧ checkBindings reg d.bindings = .ok () := by
  unfold validate at h
  cases hp : checkPorts d.bindings Port.all with
  | error r => rw [hp] at h; simp at h
  | ok u => rw [hp] at h; simp only at h; exact ⟨by cases u; rfl, h⟩

theorem checkBinding_ok (reg : List Adapter) (b : Binding) (h : checkBinding reg b = .ok ()) :
    ∃ a, findAdapter reg b = some a ∧ checkConfig b.port a.keys b.config = .ok () := by
  unfold checkBinding at h
  cases hf : findAdapter reg b with
  | none =>
    rw [hf] at h
    simp only at h
    split at h <;> simp at h
  | some a => rw [hf] at h; exact ⟨a, rfl, h⟩

theorem findAdapter_some (reg : List Adapter) (b : Binding) (a : Adapter) (h : findAdapter reg b = some a) :
    a ∈ reg ∧ a.id = b.adapter ∧ a.port = b.port := by
  unfold findAdapter at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem checkConfig_ok (port : Port) (keys : List ConfigKey) (config : List (String × Value)) (h : checkConfig port keys config = .ok ()) :
    checkKeys port config keys = .ok () := by
  unfold checkConfig at h
  cases hd : firstDup config with
  | some k => rw [hd] at h; simp at h
  | none =>
    rw [hd] at h
    simp only at h
    cases hc : checkDeclared port keys config with
    | error r => rw [hc] at h; simp at h
    | ok u => rw [hc] at h; exact h

theorem checkKeys_ok (port : Port) (config : List (String × Value)) (keys : List ConfigKey) (h : checkKeys port config keys = .ok ()) :
    ∀ k ∈ keys, config.any (fun kv => kv.1 == k.name) = true ∧
      (k.secret = true → config.all (fun kv => kv.1 != k.name || kv.2.isRef) = true) := by
  induction keys with
  | nil => intro k hk; simp at hk
  | cons j js ih =>
    intro k hk
    by_cases h1 : config.any (fun kv => kv.1 == j.name) = true
    · by_cases h2 : (j.secret && !(config.all (fun kv => kv.1 != j.name || kv.2.isRef))) = true
      · simp [checkKeys, h1, h2] at h
      · have h2' : (j.secret && !(config.all (fun kv => kv.1 != j.name || kv.2.isRef))) = false := by revert h2; cases (j.secret && !(config.all (fun kv => kv.1 != j.name || kv.2.isRef))) <;> simp
        have hrest : checkKeys port config js = .ok () := by simpa [checkKeys, h1, h2'] using h
        rcases List.mem_cons.1 hk with rfl | hk'
        · refine ⟨h1, fun hs => ?_⟩
          cases hall : config.all (fun kv => kv.1 != k.name || kv.2.isRef)
          · simp [hs, hall] at h2'
          · rfl
        · exact ih hrest k hk'
    · simp [checkKeys, h1] at h

/-- **An accepted deployment binds every required port, exactly once** (and no port twice). -/
theorem validate_complete_ports (reg : List Adapter) (d : Deployment) (h : validate reg d = .ok ()) :
    ∀ p ∈ required, countOf d.bindings p = 1 := by
  intro p hp
  have hall := checkPorts_ok _ _ (validate_ok reg d h).1 p (mem_all p)
  exact (checkPort_ok _ _ hall).2 ((mem_required p).1 hp)

/-- **An accepted deployment binds no port twice.** -/
theorem validate_at_most_once (reg : List Adapter) (d : Deployment) (h : validate reg d = .ok ()) :
    ∀ p : Port, countOf d.bindings p ≤ 1 := by
  intro p
  exact (checkPort_ok _ _ (checkPorts_ok _ _ (validate_ok reg d h).1 p (mem_all p))).1

/-- **Each binding's adapter is in the registry and is for the binding's port.** -/
theorem validate_adapter_matches_port (reg : List Adapter) (d : Deployment) (h : validate reg d = .ok ()) :
    ∀ b ∈ d.bindings, ∃ a ∈ reg, a.id = b.adapter ∧ a.port = b.port := by
  intro b hb
  obtain ⟨a, hf, _⟩ := checkBinding_ok reg b (checkBindings_ok reg _ (validate_ok reg d h).2 b hb)
  obtain ⟨hm, h1, h2⟩ := findAdapter_some reg b a hf
  exact ⟨a, hm, h1, h2⟩

/-- **No secret is ever written into a deployment**: under a key its adapter declares secret, a binding holds no `plain` value, whatever the value looks like. -/
theorem validate_no_plain_secret (reg : List Adapter) (d : Deployment) (h : validate reg d = .ok ()) :
    ∀ b ∈ d.bindings, ∃ a ∈ reg, a.id = b.adapter ∧ a.port = b.port ∧
      ∀ k ∈ a.keys, k.secret = true → ∀ j, (k.name, Value.plain j) ∉ b.config := by
  intro b hb
  obtain ⟨a, hf, hc⟩ := checkBinding_ok reg b (checkBindings_ok reg _ (validate_ok reg d h).2 b hb)
  obtain ⟨hm, h1, h2⟩ := findAdapter_some reg b a hf
  refine ⟨a, hm, h1, h2, fun k hk hs j hmem => ?_⟩
  have hall := (checkKeys_ok _ _ _ (checkConfig_ok _ _ _ hc) k hk).2 hs
  have := List.all_eq_true.1 hall (k.name, Value.plain j) hmem
  simp [Value.isRef] at this

/-- **A declared key that is absent is refused**: the binding's adapter (the registry's first for its id and port) declares a key the configuration lacks. -/
theorem validate_refuses_missing_key (reg : List Adapter) (d : Deployment) (b : Binding) (a : Adapter) (k : ConfigKey)
    (hb : b ∈ d.bindings) (hf : findAdapter reg b = some a) (hk : k ∈ a.keys) (habsent : b.config.any (fun kv => kv.1 == k.name) = false) :
    validate reg d ≠ .ok () := by
  intro h
  obtain ⟨a', hf', hc⟩ := checkBinding_ok reg b (checkBindings_ok reg _ (validate_ok reg d h).2 b hb)
  rw [hf] at hf'
  cases hf'
  have := (checkKeys_ok _ _ _ (checkConfig_ok _ _ _ hc) k hk).1
  rw [habsent] at this
  cases this

/-- **A port bound twice is refused.** -/
theorem validate_refuses_double_binding (reg : List Adapter) (d : Deployment) (p : Port) (hp : 1 < countOf d.bindings p) :
    validate reg d ≠ .ok () := by
  intro h
  have := validate_at_most_once reg d h p
  omega

/-- **A binding whose adapter is not in the registry for its port is refused** (the id may be absent, or listed for another port). -/
theorem validate_refuses_unknown_adapter (reg : List Adapter) (d : Deployment) (b : Binding)
    (hb : b ∈ d.bindings) (hf : findAdapter reg b = none) : validate reg d ≠ .ok () := by
  intro h
  obtain ⟨a, hf', _⟩ := checkBinding_ok reg b (checkBindings_ok reg _ (validate_ok reg d h).2 b hb)
  rw [hf] at hf'
  cases hf'

/-- **Every secret name an accepted deployment refers to is listed.** -/
theorem secretNames_complete (reg : List Adapter) (d : Deployment) (_h : validate reg d = .ok ()) :
    ∀ b ∈ d.bindings, ∀ kv ∈ b.config, ∀ n, kv.2 = Value.secretRef n → n ∈ secretNames d := by
  intro b hb kv hkv n hn
  simp only [secretNames, List.mem_flatMap, List.mem_filterMap]
  exact ⟨b, hb, kv, hkv, by simp [hn]⟩

/-- **A binding of an unknown port is refused, naming it.** -/
theorem decode_refuses_unknown_port (j : Json) (name : String) (hn : strField j "port" = .ok name) (hu : Port.ofName name = none) :
    decodeBinding j = .error (.unknownPort name) := by
  simp [decodeBinding, hn, hu]

/-- The same, from the first binding of a deployment's list (the rest is never read). -/
theorem decodeBindings_refuses_unknown_port (j : Json) (rest : List Json) (name : String) (hn : strField j "port" = .ok name) (hu : Port.ofName name = none) :
    decodeBindings (j :: rest) = .error (.unknownPort name) := by
  simp [decodeBindings, decode_refuses_unknown_port j name hn hu]

/-! ## Witnesses: a small registry, an accepted deployment, and each refusal -/

/-- A small registry: for every port a local adapter with no keys (`local-<port>`), and two keyed adapters, a model adapter (an endpoint, and a secret key) and a queue adapter (a path). -/
def witnessReg : List Adapter :=
  Port.all.map (fun p => { id := "local-" ++ p.name, port := p, contract := 1, keys := [] }) ++
  [{ id := "keyed-model", port := .model, contract := 1, keys := [⟨"endpoint", false⟩, ⟨"api_key", true⟩] },
   { id := "file-queue", port := .queue, contract := 1, keys := [⟨"path", false⟩] }]

def queueBinding : Binding := { port := .queue, adapter := "file-queue", config := [("path", .plain (Json.str "/q"))] }

def modelBinding : Binding :=
  { port := .model, adapter := "keyed-model", config := [("endpoint", .plain (Json.str "http://localhost:1")), ("api_key", .secretRef "MODEL_KEY")] }

/-- Every other required port, on its local adapter. -/
def others : List Binding :=
  (required.filter (fun p => p != .queue && p != .model)).map (fun p => { port := p, adapter := "local-" ++ p.name, config := [] })

/-- A deployment: the queue on the file adapter, the model on the keyed one, every other required port on its local adapter; no view feed and no gateway. -/
def witnessDep : Deployment := { id := "laptop", bindings := queueBinding :: modelBinding :: others }

/-- The deployment is accepted: every hypothesis of the theorems above can hold. -/
example : validate witnessReg witnessDep = .ok () := rfl

example : required.length = 12 ∧ Port.viewFeed ∉ required ∧ Port.gateway ∉ required := by decide +kernel

/-- `validate_complete_ports`: every required port is bound once. -/
example : (required.all fun p => countOf witnessDep.bindings p = 1) = true := by decide +kernel

/-- `validate_no_plain_secret` is not vacuous: an accepted binding whose adapter declares a secret key, held as a reference. -/
example : modelBinding ∈ witnessDep.bindings ∧ (("api_key" : String), Value.secretRef "MODEL_KEY") ∈ modelBinding.config ∧
    ∃ a, findAdapter witnessReg modelBinding = some a ∧ (⟨"api_key", true⟩ : ConfigKey) ∈ a.keys :=
  ⟨by simp [witnessDep], by simp [modelBinding], { id := "keyed-model", port := .model, contract := 1, keys := [⟨"endpoint", false⟩, ⟨"api_key", true⟩] }, by decide +kernel, by decide +kernel⟩

/-- `secretNames_complete` is not vacuous: the one secret reference is listed. -/
example : secretNames witnessDep = ["MODEL_KEY"] := rfl

/-- A secret written as a literal is refused, naming the port and the key. -/
example : validate witnessReg { witnessDep with bindings := queueBinding :: { modelBinding with config := [("endpoint", .plain (Json.str "e")), ("api_key", .plain (Json.str "sk-123"))] } :: others }
    = .error (.plainSecret .model "api_key") := rfl

/-- A missing key: the hypotheses of `validate_refuses_missing_key` hold here, and the refusal names the key. -/
def noKeyBinding : Binding := { modelBinding with config := [("endpoint", .plain (Json.str "e"))] }

def noKeyDep : Deployment := { witnessDep with bindings := queueBinding :: noKeyBinding :: others }

example : validate witnessReg noKeyDep = .error (.missingKey .model "api_key") := rfl

example : validate witnessReg noKeyDep ≠ .ok () :=
  validate_refuses_missing_key witnessReg noKeyDep noKeyBinding { id := "keyed-model", port := .model, contract := 1, keys := [⟨"endpoint", false⟩, ⟨"api_key", true⟩] } ⟨"api_key", true⟩
    (by simp [noKeyDep]) (by decide +kernel) (by simp) rfl

/-- A port bound twice: the hypothesis of `validate_refuses_double_binding` holds here. -/
def doubleDep : Deployment := { witnessDep with bindings := witnessDep.bindings ++ [{ port := .state, adapter := "local-state", config := [] }] }

example : 1 < countOf doubleDep.bindings .state := by decide +kernel

example : validate witnessReg doubleDep = .error (.doubleBinding .state) := rfl

example : validate witnessReg doubleDep ≠ .ok () := validate_refuses_double_binding _ _ .state (by decide +kernel)

/-- An adapter not in the registry, and one listed for another port. -/
def strayBinding : Binding := { port := .clock, adapter := "no-such-adapter", config := [] }

def strayDep : Deployment := { witnessDep with bindings := strayBinding :: queueBinding :: modelBinding :: others.filter (fun b => b.port != .clock) }

example : findAdapter witnessReg strayBinding = none := by decide +kernel

example : validate witnessReg strayDep = .error (.unknownAdapter .clock "no-such-adapter") := rfl

example : validate witnessReg strayDep ≠ .ok () := validate_refuses_unknown_adapter _ _ strayBinding (by simp [strayDep]) (by decide +kernel)

example : validate witnessReg { witnessDep with bindings := { port := .clock, adapter := "local-state", config := [] } :: queueBinding :: modelBinding :: others.filter (fun b => b.port != .clock) }
    = .error (.adapterForOtherPort "local-state" .clock) := rfl

/-- A required port left unbound is refused; an optional one may be, and may be bound. -/
example : validate witnessReg { witnessDep with bindings := witnessDep.bindings.filter (fun b => b.port != .alert) } = .error (.missingPort .alert) := rfl

example : validate witnessReg { witnessDep with bindings := witnessDep.bindings ++ [{ port := .gateway, adapter := "local-gateway", config := [] }] } = .ok () := rfl

/-- A key the adapter does not declare, and a key twice. -/
example : validate witnessReg { witnessDep with bindings := queueBinding :: modelBinding :: { port := .state, adapter := "local-state", config := [("extra", .plain Json.null)] } :: (others.filter (fun b => b.port != .state)) }
    = .error (.undeclaredKey .state "extra") := rfl

example : validate witnessReg { witnessDep with bindings := queueBinding :: { modelBinding with config := modelBinding.config ++ [("endpoint", .plain Json.null)] } :: others }
    = .error (.duplicateKey .model "endpoint") := rfl

/-! ### Decoding -/

def witnessBindingJson (p a : String) : Json := Json.mkObj [("port", Json.str p), ("adapter", Json.str a)]

example : (decodeBinding (Json.mkObj [("port", "model"), ("adapter", "keyed-model"), ("config", Json.mkObj [("api_key", Json.mkObj [("secret", "MODEL_KEY")])])])).toOption.map (fun b => (b.port, b.adapter, b.config.map (fun kv => kv.2.isRef)))
    = some (.model, "keyed-model", [true]) := rfl

/-- A literal string is plain at decode time: `validate` is what refuses it for a secret key. -/
example : (decodeBinding (Json.mkObj [("port", "model"), ("adapter", "keyed-model"), ("config", Json.mkObj [("api_key", Json.str "sk-123")])])).toOption.map (fun b => b.config.map (fun kv => kv.2.isRef))
    = some [false] := rfl

/-- The hypotheses of `decode_refuses_unknown_port` hold, and the refusal names the port. -/
example : strField (witnessBindingJson "bogus" "x") "port" = .ok "bogus" ∧ Port.ofName "bogus" = none := ⟨rfl, by decide +kernel⟩

example : decodeBinding (witnessBindingJson "bogus" "x") = .error (.unknownPort "bogus") :=
  decode_refuses_unknown_port _ "bogus" rfl (by decide +kernel)

example : decode (Json.mkObj [("id", "d"), ("bindings", Json.arr #[witnessBindingJson "queue" "q", witnessBindingJson "bogus" "x"])]) = .error (.unknownPort "bogus") := rfl

example : decode (Json.mkObj [("id", "d"), ("bindings", Json.arr #[witnessBindingJson "queue" "q", witnessBindingJson "queue" "r"])]) = .error (.doubleBinding .queue) := rfl

example : decode (Json.mkObj [("id", "d")]) = .error (.missing "bindings") := rfl

example : (decode (Json.mkObj [("id", "d"), ("bindings", Json.arr #[witnessBindingJson "queue" "q", witnessBindingJson "clock" "c"])])).toOption.map (·.bindings.length) = some 2 := rfl


/-! ## Refusal messages, Registry JSON Decoders, `parseAndValidate`, and `bindingFor` -/

/-- Human-readable message for a `Refusal`. -/
def Refusal.message : Refusal → String
  | .missing field => "missing required field: " ++ field
  | .wrongType field => "wrong type for field: " ++ field
  | .unknownPort name => "unknown port: " ++ name
  | .doubleBinding p => "port bound more than once: " ++ p.name
  | .missingPort p => "missing required port: " ++ p.name
  | .unknownAdapter p a => "unknown adapter `" ++ a ++ "` for port `" ++ p.name ++ "`"
  | .adapterForOtherPort a p => "adapter `" ++ a ++ "` is not for port `" ++ p.name ++ "`"
  | .missingKey p k => "missing config key `" ++ k ++ "` for port `" ++ p.name ++ "`"
  | .plainSecret p k => "plain value forbidden for secret key `" ++ k ++ "` on port `" ++ p.name ++ "`"
  | .undeclaredKey p k => "undeclared config key `" ++ k ++ "` for port `" ++ p.name ++ "`"
  | .duplicateKey p k => "duplicate config key `" ++ k ++ "` for port `" ++ p.name ++ "`"

/-- Typed error for parsing and decoding deployments and adapter registries. -/
inductive PortError where
  | jsonParse (msg : String)
  | refusal (r : Refusal)
  deriving DecidableEq, Repr

/-- Human-readable message for `PortError`. -/
def PortError.message : PortError → String
  | .jsonParse msg => s!"json parse error: {msg}"
  | .refusal r => r.message

/-- Decode one `ConfigKey` object (`{"name": ..., "secret": ...}`). -/
def decodeConfigKey (j : Json) : Except PortError ConfigKey := do
  let name ← match j.getObjValAs? String "name" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "keys[].name"))
  let secret ← match j.getObjValAs? Bool "secret" with
    | .ok b => .ok b
    | .error _ => .error (.refusal (.wrongType "keys[].secret"))
  pure { name, secret }

/-- Decode one `Adapter` object from an adapter registry. -/
def decodeAdapter (j : Json) : Except PortError Adapter := do
  let id ← match j.getObjValAs? String "id" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "adapter.id"))
  let portName ← match j.getObjValAs? String "port" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "adapter.port"))
  let port ← match Port.ofName portName with
    | some p => .ok p
    | none => .error (.refusal (.unknownPort portName))
  let contract := (j.getObjValAs? Nat "contract").toOption.getD 1
  let keys ← match j.getObjVal? "keys" with
    | .error _ => .ok []
    | .ok kj =>
      match kj.getArr? with
      | .error _ => .error (.refusal (.wrongType "adapter.keys"))
      | .ok arr => arr.toList.mapM decodeConfigKey
  pure { id, port, contract, keys }

/-- Decode an `Adapter` registry from a JSON array. -/
def decodeRegistry (j : Json) : Except PortError (List Adapter) := do
  match j.getArr? with
  | .error _ => .error (.refusal (.wrongType "registry"))
  | .ok arr => arr.toList.mapM decodeAdapter

/-- Parse and decode a `Deployment` from raw JSON text, then validate it against `reg`. -/
def parseAndValidate (reg : List Adapter) (raw : String) : Except PortError Deployment := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  let dep ← match decode j with
    | .ok d => .ok d
    | .error r => .error (.refusal r)
  match validate reg dep with
  | .ok () => .ok dep
  | .error r => .error (.refusal r)

/-- Look up the binding for `p` in `d`. -/
def bindingFor (d : Deployment) (p : Port) : Option Binding :=
  d.bindings.find? (fun b => decide (b.port = p))

/-! ### Theorems on `Refusal.message`, Registry Decoders, `parseAndValidate`, and `bindingFor` -/

private theorem append_ne_empty_left (a b : String) (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h
  have hlen : (a ++ b).length = 0 := by rw [h]; rfl
  rw [String.length_append] at hlen
  have ha0 : a.length = 0 := by omega
  exact ha (String.length_eq_zero_iff.mp ha0)

/-- Every `Refusal.message` is non-empty. -/
theorem refusal_message_nonempty (r : Refusal) : r.message ≠ "" := by
  cases r with
  | missing f => exact append_ne_empty_left "missing required field: " f (by decide)
  | wrongType f => exact append_ne_empty_left "wrong type for field: " f (by decide)
  | unknownPort n => exact append_ne_empty_left "unknown port: " n (by decide)
  | doubleBinding p => exact append_ne_empty_left "port bound more than once: " p.name (by decide)
  | missingPort p => exact append_ne_empty_left "missing required port: " p.name (by decide)
  | unknownAdapter p a =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "unknown adapter `" _ (by decide)
  | adapterForOtherPort a p =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "adapter `" _ (by decide)
  | missingKey p k =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "missing config key `" _ (by decide)
  | plainSecret p k =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "plain value forbidden for secret key `" _ (by decide)
  | undeclaredKey p k =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "undeclared config key `" _ (by decide)
  | duplicateKey p k =>
    simp only [Refusal.message, String.append_assoc]
    exact append_ne_empty_left "duplicate config key `" _ (by decide)

/-- Every `PortError.message` is non-empty. -/
theorem portError_message_nonempty (e : PortError) : e.message ≠ "" := by
  cases e with
  | jsonParse m => exact append_ne_empty_left "json parse error: " m (by decide)
  | refusal r => exact refusal_message_nonempty r

/-- `decodeConfigKey` fails closed when `"name"` is missing or not a string. -/
theorem decodeConfigKey_missing_name (j : Json) (e : String)
    (h : j.getObjValAs? String "name" = .error e) :
    decodeConfigKey j = .error (.refusal (.missing "keys[].name")) := by
  simp [decodeConfigKey, h, bind, Except.bind]

/-- `decodeConfigKey` fails closed when `"secret"` is missing or not a boolean. -/
theorem decodeConfigKey_wrong_secret (j : Json) (name : String) (e : String)
    (hn : j.getObjValAs? String "name" = .ok name)
    (hs : j.getObjValAs? Bool "secret" = .error e) :
    decodeConfigKey j = .error (.refusal (.wrongType "keys[].secret")) := by
  simp [decodeConfigKey, hn, hs, bind, Except.bind]

/-- `decodeConfigKey` refuses any non-object JSON value. -/
theorem decodeConfigKey_refuses_non_object (j : Json) (hno : ∀ m, j ≠ .obj m) :
    ∀ k, decodeConfigKey j ≠ .ok k := by
  intro k hok
  have hget : ∃ e, j.getObjValAs? String "name" = .error e := by
    cases j with
    | obj m => exact absurd rfl (hno m)
    | null => exact ⟨_, rfl⟩
    | bool _ => exact ⟨_, rfl⟩
    | num _ => exact ⟨_, rfl⟩
    | str _ => exact ⟨_, rfl⟩
    | arr _ => exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hget
  rw [decodeConfigKey_missing_name j e he] at hok
  cases hok

/-- `decodeAdapter` fails closed when `"id"` is missing or not a string. -/
theorem decodeAdapter_missing_id (j : Json) (e : String)
    (h : j.getObjValAs? String "id" = .error e) :
    decodeAdapter j = .error (.refusal (.missing "adapter.id")) := by
  simp [decodeAdapter, h, bind, Except.bind]

/-- `decodeAdapter` fails closed on an unknown port name, naming it. -/
theorem decodeAdapter_unknown_port (j : Json) (id portName : String)
    (hid : j.getObjValAs? String "id" = .ok id)
    (hp : j.getObjValAs? String "port" = .ok portName)
    (hu : Port.ofName portName = none) :
    decodeAdapter j = .error (.refusal (.unknownPort portName)) := by
  simp [decodeAdapter, hid, hp, hu, bind, Except.bind]

/-- `decodeAdapter` refuses any non-object JSON value. -/
theorem decodeAdapter_refuses_non_object (j : Json) (hno : ∀ m, j ≠ .obj m) :
    ∀ a, decodeAdapter j ≠ .ok a := by
  intro a hok
  have hget : ∃ e, j.getObjValAs? String "id" = .error e := by
    cases j with
    | obj m => exact absurd rfl (hno m)
    | null => exact ⟨_, rfl⟩
    | bool _ => exact ⟨_, rfl⟩
    | num _ => exact ⟨_, rfl⟩
    | str _ => exact ⟨_, rfl⟩
    | arr _ => exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hget
  rw [decodeAdapter_missing_id j e he] at hok
  cases hok

/-- `decodeRegistry` fails closed on any non-array JSON value. -/
theorem decodeRegistry_refuses_non_array (j : Json) (harr : ∀ a, j ≠ .arr a) :
    decodeRegistry j = .error (.refusal (.wrongType "registry")) := by
  have hget : ∃ e, j.getArr? = .error e := by
    cases j with
    | arr a => exact absurd rfl (harr a)
    | null => exact ⟨_, rfl⟩
    | bool _ => exact ⟨_, rfl⟩
    | num _ => exact ⟨_, rfl⟩
    | str _ => exact ⟨_, rfl⟩
    | obj _ => exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hget
  simp [decodeRegistry, he]

/-- `parseAndValidate` maps `Json.parse` errors to `.jsonParse` without masking them. -/
theorem parseAndValidate_bad_json (reg : List Adapter) (raw e : String)
    (h : Json.parse raw = .error e) :
    parseAndValidate reg raw = .error (.jsonParse e) := by
  simp [parseAndValidate, h, bind, Except.bind]

/-- Every deployment accepted by `parseAndValidate` parsed, decoded, and passed `validate`. -/
theorem parseAndValidate_ok (reg : List Adapter) (raw : String) (dep : Deployment)
    (h : parseAndValidate reg raw = .ok dep) :
    ∃ j, Json.parse raw = .ok j ∧ decode j = .ok dep ∧ validate reg dep = .ok () := by
  unfold parseAndValidate at h
  cases hp : Json.parse raw with
  | error e => simp [hp, bind, Except.bind] at h
  | ok j =>
    simp only [hp, bind, Except.bind] at h
    cases hd : decode j with
    | error r => simp [hd] at h
    | ok d =>
      simp only [hd] at h
      cases hv : validate reg d with
      | error r => simp [hv] at h
      | ok u =>
        simp only [hv] at h
        cases h
        refine ⟨j, rfl, hd, ?_⟩
        cases u; exact hv

/-- Every deployment accepted by `parseAndValidate` binds every required port once. -/
theorem parseAndValidate_complete_ports (reg : List Adapter) (raw : String) (dep : Deployment)
    (h : parseAndValidate reg raw = .ok dep) :
    ∀ p ∈ required, countOf dep.bindings p = 1 := by
  obtain ⟨_, _, _, hv⟩ := parseAndValidate_ok reg raw dep h
  exact validate_complete_ports reg dep hv

/-- Every deployment accepted by `parseAndValidate` has no plain value under a declared secret key. -/
theorem parseAndValidate_no_plain_secret (reg : List Adapter) (raw : String) (dep : Deployment)
    (h : parseAndValidate reg raw = .ok dep) :
    ∀ b ∈ dep.bindings, ∃ a ∈ reg, a.id = b.adapter ∧ a.port = b.port ∧
      ∀ k ∈ a.keys, k.secret = true → ∀ j, (k.name, Value.plain j) ∉ b.config := by
  obtain ⟨_, _, _, hv⟩ := parseAndValidate_ok reg raw dep h
  exact validate_no_plain_secret reg dep hv

/-- `bindingFor d p = some b` implies `b ∈ d.bindings` and `b.port = p`. -/
theorem bindingFor_some (d : Deployment) (p : Port) (b : Binding)
    (h : bindingFor d p = some b) :
    b ∈ d.bindings ∧ b.port = p := by
  unfold bindingFor at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- `bindingFor d p = none` implies no binding in `d.bindings` is for `p`. -/
theorem bindingFor_none (d : Deployment) (p : Port)
    (h : bindingFor d p = none) :
    ∀ b ∈ d.bindings, b.port ≠ p := by
  intro b hb hp
  unfold bindingFor at h
  have := List.find?_eq_none.mp h b hb
  simp [hp] at this

/-- Every required port of a `parseAndValidate`-accepted deployment has a `bindingFor` entry. -/
theorem parseAndValidate_bindingFor_required (reg : List Adapter) (raw : String) (dep : Deployment)
    (h : parseAndValidate reg raw = .ok dep) (p : Port) (hp : p ∈ required) :
    ∃ b, bindingFor dep p = some b ∧ b.port = p := by
  have hcnt := parseAndValidate_complete_ports reg raw dep h p hp
  cases hbf : bindingFor dep p with
  | some b => exact ⟨b, rfl, (bindingFor_some dep p b hbf).2⟩
  | none =>
    have hnone := bindingFor_none dep p hbf
    have hzero : countOf dep.bindings p = 0 := by
      unfold countOf
      rw [List.countP_eq_zero]
      intro b hb
      simpa using hnone b hb
    omega

/-! ### Non-vacuity witnesses for `Refusal.message`, registry decoders, `parseAndValidate`, and `bindingFor` -/

example : (Refusal.unknownPort "bogus").message = "unknown port: bogus" := rfl

example : (Refusal.plainSecret .model "api_key").message ≠ "" := refusal_message_nonempty _

example : (PortError.jsonParse "bad").message = "json parse error: bad" := rfl

example : (PortError.refusal (.missingPort .alert)).message ≠ "" := portError_message_nonempty _

example :
    decodeConfigKey (Json.mkObj [("name", Json.str "api_key"), ("secret", Json.bool true)])
      = .ok ⟨"api_key", true⟩ := rfl

example :
    decodeConfigKey (Json.str "not-an-object") ≠ .ok ⟨"api_key", true⟩ :=
  decodeConfigKey_refuses_non_object (Json.str "not-an-object") (fun _ h => by cases h) _

example :
    decodeAdapter (Json.mkObj
      [ ("id", Json.str "keyed-model")
      , ("port", Json.str "model")
      , ("contract", Json.num 1)
      , ("keys", Json.arr #[ Json.mkObj [("name", Json.str "endpoint"), ("secret", Json.bool false)]
                           , Json.mkObj [("name", Json.str "api_key"), ("secret", Json.bool true)] ]) ])
      = .ok { id := "keyed-model", port := .model, contract := 1, keys := [⟨"endpoint", false⟩, ⟨"api_key", true⟩] } := rfl

example :
    decodeAdapter (Json.mkObj [("id", Json.str "x"), ("port", Json.str "bogus")])
      = .error (.refusal (.unknownPort "bogus")) :=
  decodeAdapter_unknown_port _ "x" "bogus" rfl rfl (by decide +kernel)

example :
    decodeRegistry (Json.arr #[
      Json.mkObj [("id", Json.str "file-queue"), ("port", Json.str "queue"), ("contract", Json.num 1),
        ("keys", Json.arr #[Json.mkObj [("name", Json.str "path"), ("secret", Json.bool false)]])]
    ]) = .ok [{ id := "file-queue", port := .queue, contract := 1, keys := [⟨"path", false⟩] }] := rfl

example :
    decodeRegistry (Json.mkObj [("not", Json.str "array")])
      = .error (.refusal (.wrongType "registry")) :=
  decodeRegistry_refuses_non_array (Json.mkObj [("not", Json.str "array")]) (fun _ h => by cases h)

/-- `parseAndValidate` helper for pre-parsed JSON: decode then validate. -/
def decodeAndValidate (reg : List Adapter) (j : Json) : Except PortError Deployment := do
  let dep ← match decode j with
    | .ok d => .ok d
    | .error r => .error (.refusal r)
  match validate reg dep with
  | .ok () => .ok dep
  | .error r => .error (.refusal r)

theorem parseAndValidate_ok_json (reg : List Adapter) (raw : String) (j : Json)
    (h : Json.parse raw = .ok j) :
    parseAndValidate reg raw = decodeAndValidate reg j := by
  simp [parseAndValidate, decodeAndValidate, h, bind, Except.bind]

example :
    let j := Json.mkObj
      [ ("id", Json.str "cloud-worker")
      , ("bindings", Json.arr (
          [ Json.mkObj [("port", Json.str "queue"), ("adapter", Json.str "file-queue"),
              ("config", Json.mkObj [("path", Json.str "/q")])]
          , Json.mkObj [("port", Json.str "model"), ("adapter", Json.str "keyed-model"),
              ("config", Json.mkObj [("endpoint", Json.str "http://localhost:1"), ("api_key", Json.mkObj [("secret", Json.str "MODEL_KEY")])])]
          ] ++ (required.filter (fun p => p != .queue && p != .model)).map fun p =>
            Json.mkObj [("port", Json.str p.name), ("adapter", Json.str ("local-" ++ p.name))]).toArray) ]
    (decodeAndValidate witnessReg j).toOption.map (fun d => (d.id, secretNames d, (bindingFor d .model).map (·.adapter)))
      = some ("cloud-worker", ["MODEL_KEY"], some "keyed-model") := rfl

example : parseAndValidate witnessReg "{not json" ≠ .ok witnessDep := by
  intro h
  obtain ⟨j, hp, _, _⟩ := parseAndValidate_ok witnessReg "{not json" witnessDep h
  have hbad : (Json.parse "{not json").isOk = true := by rw [hp]; rfl
  have hfalse : (Json.parse "{not json").isOk = false := by native_decide
  rw [hbad] at hfalse
  cases hfalse

example : (bindingFor witnessDep .model).map (·.adapter) = some "keyed-model" := rfl

example : (bindingFor witnessDep .gateway).isNone = true := rfl

end LungSpec.Deployment
