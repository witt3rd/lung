# 0072: A project has its own provider profile: its models, its credential source and its allowance, per project

Status: proposed (2026-11-21). **Documents only**: no `spec/`, `impl/`, `pool/`, `scripts/`, profile or charter changes come with this page; the owner chooses before any code, and the work lands in the order of "The slices". Builds on 0053 (the project as data: the charter), 0030 and 0034 (the router and the host's `classes` registry), 0043 (the worker: `WorkEnv`, `WorkLaunch`), 0070 (the cloud factory: a sandbox never holds a long-lived secret; a broker mints per run), 0071 (one abstraction over every allowance: unit, grant, period, a shared ledger), 0036 (the family), 0062 (core first), and `docs/limits.md` ("No caps, no limits of our own").

## The direction, and what blocks it today

The owner's direction: different projects use different provider setups. One project has its own OpenRouter key and its preferred models; another has another key and other models; another logs in with a subscription. **Today that cannot be said**, for two reasons, both read in the files named here:

1. **Models are host-wide.** `WorkEnv.Profile.model` is the host profile's `model` (`LUNG_MODEL` with no router) and a route's model comes from the host's `classes` registry (`WorkEnv.Route`, `docs/limits.md` on `LUNG_REASONING` and `LUNG_CACHE`). Every project served by a host gets that host's models, spelled in that host's words for reasoning and caching.
2. **The secret scope is a constant.** `WorkLaunch.tail` is `" doppler run -p fleet -c dev_work --"` and `launch members` is `"env " ++ members ++ tail`: every agent of every project on every host is started inside the same secret scope, so it holds every key that scope holds. One project's key cannot be kept from another project's agent, and one project's spend cannot be told from another's by anything but the item's `project` field. (The same constant is a name of a product in `spec/`, against "generic and open source"; it goes away with this decision.) Two smaller constants of the same kind: `WorkLaunch.seamsWith` writes `LUNG_PROVIDER=openrouter` for every run, and `WorkEnv.admitted` lets any host `agent_env` entry named `LUNG_...` reach the agent, so a host-wide setting is a second way a host-wide secret could arrive.

What this decision does: it gives the project a **provider profile**, typed, kept by reference to anything secret, split between what the fleet WANTS and what a host can FACT, resolved once at claim into a typed value that builds the agent's environment and its launch; and it states the isolation of keys between projects as theorems and the least-privilege rules for the credentials themselves. The cloud (0070) is the same type with one more source (`broker`).

## 1. What a project's provider profile is (typed data)

All of it is DATA. Nothing below is a constant of the code, a provider name, a model name or a number of ours. A model id, a word, a name of a scope is a string the profile carries. A **reference is a name, never a value**: the type of a reference is an identifier over a closed character set (letters, digits, `-`, `_`, `.`; no space, quote or shell metacharacter), so no secret-shaped or shell-shaped text can be written as one, and the decoder refuses anything else naming the key.

```
ProviderProfile
  kind        : ProviderKind              -- the wire adapter's id (what `LUNG_PROVIDER` is today); data, with
                                          -- the adapter's descriptor: its credential KEYS (the environment names
                                          -- its agent core reads a key from), as data of the port
  models      : ProjectModels
  defaults    : Defaults
  credential  : CredentialSource          -- REQUIRED. No default of ours. Absent = the profile does not decode
  allowance   : Allowance                 -- 0071's record; REQUIRED; its id is this credential's id

ProjectModels
  fast, everyday, frontier : ClassEntry   -- the three classes; each REQUIRED (a class the router can name must resolve)
  routeDefault : ClassName                -- the class used when no router answers (today's `profile.model`);
                                          -- REQUIRED: today's `model` key is exactly `everyday`'s model, so a
                                          -- project that wants another default says which class
ClassEntry                                -- EXACTLY the type the host's `classes` registry entry decodes into today
  model     : String                      -- `LUNG_MODEL` for the class
  reasoning : Option (level -> word)      -- the project's own spelling of the levels the router may choose;
                                          -- the spec maps nothing (docs/limits.md)
  cache     : Option String               -- the class's cache word (`breakpoint` appends the marker)
Defaults
  reasoning : Option word                 -- used for a class entry that names no reasoning
  cache     : Option String               -- used for a class entry that names no cache word

CredentialSource  (closed; each by REFERENCE)
  | scope (ref)   -- a secret scope that holds ONLY this project's runtime key. Delivered by injection:
                  -- the launch's tail is the operator's launcher for that scope (host data, below)
  | login (ref)   -- an OAuth login profile (a subscription): a stored login the agent core reads and refreshes.
                  -- Delivered by FILE: the member is the store's PATH (a reference), never the token
  | broker (ref)  -- a broker that MINTS a per-run key (0070 amendment 2). Delivered by FILE: the harness
                  -- mints before the agent starts, writes the key to a 0600 file under the run's scratch and
                  -- the member is that file's path; the key is revoked when the run ends
```

Why these fields and not more:

- **Models per class, with the words.** The reasoning and cache words belong to a MODEL, not to a host: the host's `classes` entry says `breakpoint` for the route that needs the marker, `high` for a model that takes it. If a project changes the model of a class and kept the host's word, it would send a word spelled for another model. So **a project's class entry REPLACES the host's entry for that class whole; it is never merged field by field**. A field the project's entry leaves out takes the project's `defaults`, and if those name none, **none** (never the host's value). The router (0030, 0034) is unchanged: it asks for a class and a level and reads the entry it is given.
- **The project's defaults for reasoning and caching** are the `defaults` record: "this project wants `low` unless a class says otherwise", "this project's provider takes the cache marker everywhere". They are a convenience for the three entries, not a fourth class. Order of resolution of one word for a class: the project's class entry, then the project's `defaults`, then nothing.
- **One credential and one provider kind per project, in this decision.** *(Superseded by the 2026-11-22 Addendum below: a project's `ProviderProfile` now carries an ordered list of provider entries and an ordered route per class with fallbacks.)* The three classes of a project all route through its one credential. A project that wants its fast model on a different provider from its frontier model is a later decision (a list of credentials keyed by class); the closed type grows then, and nothing here prevents it. Argument: the owner's examples are all one setup per project; a second credential per project doubles every isolation statement for no case anyone has named.
- **The allowance is the credential's, one to one.** 0071's `Allowance` (`id`, `unit`, `grant`, `period`, `source`, `overage`, `floor`, `check`) is carried whole in the profile. A project's runtime key has its own grant (the key's spend limit at the provider is the grant of a `money` allowance with a `reported` or `both(lower)` source), its own period, and so **its own ledger** (0071 section 3: the ledger is keyed by allowance id). Two rules, checked when the charters are read (`Fleet.wellFormed`): a credential reference appears in ONE charter, and an allowance id appears with ONE credential reference. Hosts that share a credential share the id (0071), and two projects never share an id unless they are the same credential, which the first rule forbids. The charter's `budget` (0053: what the project is expected to spend per window) stays as it is, a statement of expectation; the allowance is the credential's permission. A `budget` above the allowance's grant can never be spent: that is shown by the view as a typed fact and decided by no threshold (slice 7, optional).
- **A profile is a typed charter field, `provider`, optional.** It lives in `docs/charters/<project>.json` beside `goals`, `budget` and `autonomy`; the charter's `version` is bumped when it changes. A malformed `provider` block **never makes the charter unreadable**: today one charter that cannot be read refuses the whole `fleet-view` (`docs/pool-hosts.md`), and a provider block is exactly the kind of field an owner will mistype. The charter reader carries `provider` as `Option (Except Refusal ProviderProfile)`: the charter, and the view, stay readable, the project's items refuse at claim with `profileUndecodable(key)` (section 3), and the view shows one typed alert for the project.

An illustration of one charter's block (a made-up project; every value is an example, nothing a default):

```json
"provider": {
  "kind": "<provider adapter id>",
  "models": {
    "fast":     {"model": "<model id>"},
    "everyday": {"model": "<model id>", "cache": "breakpoint"},
    "frontier": {"model": "<model id>", "reasoning": {"low": "low", "high": "high"}},
    "routeDefault": "everyday"
  },
  "defaults": {"reasoning": null, "cache": null},
  "credential": {"source": "scope", "ref": "example-runtime"},
  "allowance": {"id": "example-runtime", "unit": "money(USD)", "grant": {"balance": null},
                "period": "none", "source": "both(lower)", "overage": "refused", "check": ["claim"]}
}
```

## 2. Where it lives: the split between FLEET data and HOST data

**The rule: the fleet owns every WANT; a host owns every FACT; a host can only say no.**

| | FLEET data (the charter, landed like any change; one copy, so every host agrees) | HOST data (`~/.lung/host.json`; true on this machine) |
|---|---|---|
| what runs | `kind`; the three class entries and `routeDefault`; `defaults` | nothing: a host never changes a model or a word of a profiled project |
| what pays | the `allowance` (unit, grant, period, source, overage, floor, check); the allowance id | nothing: the ledger is shared in the queue's store (0071) |
| which credential | the source KIND and its REFERENCE (`scope`, `login` or `broker`, and the name) | `credentials.<ref>`: whether the credential is available HERE and how to fetch it (below) |
| whether this host serves the project | (the profile's `repos` already says which projects a host serves) | `repos`, `repo_urls`, `credentials`, the flag |

Host keys, new, all optional and absent = today (section 3):

```
"provider_profiles": 1                       -- the flag. Absent or 0: everything as today, byte for byte
"default_launcher":  ["<word>", ...]         -- the launcher for a project with NO profile (compatibility): today's tail as data
"credentials": { "<ref>": {                  -- one entry per credential THIS host may use; the key is the charter's reference
     "project": "<project>",                 -- the ONE project this binding serves; must be in `repos`
     "scope":  {"launcher": ["<word>", ...], -- the operator's command prefix that runs the agent inside the scope
                "names":    ["<word>", ...]} -- the operator's command that prints the scope's secret NAMES, never values
   | "login":  {"store": "<path>"}           -- where this host keeps that project's login
   | "broker": {"endpoint": "<url>", "identity": "<ref of this host's own run identity>"} } }
```

A launcher is the operator's PORT (a command), as the profile's `prep.<project>` and the queue's address are: its words are data and each must be in the safe character set (no quoting is ever guessed; a word outside it is a refusal naming the key, `launcher_words_safe`). Nothing in `spec/` names a secret-store product; the repository's own hosts write whatever launcher they use in their own profiles.

**The argument for the split.**
- *Why not the host alone* (extend `model`, `classes` per project on each host). Hosts would disagree on what a project runs: the same item would use one model on one host and another on a second, a change would need five hand-edits, and nothing landed would show what a project's agents ran under. The charter is landed, reviewed by the gate, versioned and recorded in the run's journal. A project's WANT must be one text.
- *Why not the fleet alone* (put the launcher and the store path in the charter). A charter is a file in a git repository (this one is public and generic). A path or a launcher in it is a fact that is false on most machines, differs per host and per operator, and a charter that carried where secrets are kept would be a map for anyone who reads the repository. Whether a credential is AVAILABLE here and how to reach it is a fact about a machine.
- *Why the host may only decline.* If a host could override a want, the fleet's data would not be the truth and the isolation statements below would have a hole at every host. If a host can only decline, the worst a bad or stale host profile does is to take no item of the project: availability is lost, never isolation and never the project's choices (`host_only_declines`).

**When they disagree** (each is a typed value of `Resolution`, section 3; none is ever "make do with something else"):

| the disagreement | what happens |
|---|---|
| the charter names reference R and this host has no `credentials.R` | **decline here** (`noHostBinding R`): the item stays `ready`, no outcome, no block, as the memory reserve (0071, pool-hosts); a host that has R takes it. If no host has R the item waits, visible in the queue's own snapshot. A fleet-wide "unservable" alert would need hosts to publish the NAMES of the references they hold; that is optional (slice 7) |
| `credentials.R.project` is not this project | **decline here** (`bindingNotYours`). A misconfigured host takes nothing, never hands a project another project's credential |
| the host's binding is of another kind than the charter's (`login` against `scope`) | **decline here** (`kindMismatch`). The charter says what, the host says whether and how |
| the binding is of the right kind, but the scope's names are not exactly the runtime key's (section 5) | **decline here** (`scopeNotMinimal`), the host's log names which names are extra: a scope that holds more than the runtime key is never used |
| the project's charter has a `provider` block that does not decode, or names no credential | **refuse the item** (`profileUndecodable key`, `noCredential`): a fleet-level fact, the same on every host, so the item is finished once with one outcome `blocked` of a typed kind that needs a person (it is not an infrastructure kind: `--requeue` never resends it) |
| a host with the flag off | it ignores `provider`, and runs today's path for every project (a host not yet rolled does not know the field; this is the compatibility path, and it is the ONLY way a profiled project's item can run on the host's shared scope: roll order below) |
| the host's clone of the charters is older than main | the host acts on what its clone says. The charter's `version` and the profile are written into the run's first journal record, so any skew is visible after the fact and the run is replayable; stamping the item with a charter version at enqueue is a variant in "Open for the owner" |

## 3. How a worker resolves it

**The project is known at claim** (the item's `project`, as `lung-work` and `pool/enqueue` already read it). Resolution is one pure function in `spec/`, run by `lung-dispatch tick` (to decline cheaply, as `DispatchHostRead.reserveOk` does) and again by `lung-work` as its first act, before the prep and the build (the authority: it builds the environment), from the same inputs:

```
resolve : (flag : Bool) (project : Name)
          (charter : Option (Except Refusal ProviderProfile))     -- the project's own charter field only
          (host : HostFacts)                                       -- the host's flag, default_launcher, repos and credentials
          (scopeNames : Option (List String))                      -- the secret NAMES of the scope, when it was asked
          : Resolution

Resolution
  | legacy                         -- flag off, or (flag on, no profile, and the host names a default_launcher): today's path
  | use (r : ResolvedProvider)     -- models, kind, credential delivery, allowance id: all the charter's, plus the host's HOW
  | decline (why : Decline)        -- the item stays ready; another host may take it
  | refuse (why : Refusal)         -- the item ends once, blocked, typed; nothing started
```

Behaviour, in order:

1. **Flag off** (the host key `provider_profiles` absent or 0): `legacy`, whatever the charter says. Every vector for the existing behaviour is the old computation: the old `WorkEnv.agentEnv` from `profile.model` and the host's registry, `WorkLaunch.launch` with `WorkLaunch.tail`. `profile_absent_unchanged` (slice 5) and `legacy_tail_eq` (slice 4) prove it for all inputs; the existing `example`s of `WorkEnv.lean` and `WorkLaunch.lean` (`launch [] = "env  doppler run -p fleet -c dev_work --"`, the `decide` witnesses) and `Lung.WorkEnvCheck` and `Lung.WorkLaunchCheck` are the vectors and pass **unchanged**. A golden that has to be regenerated means the change altered behaviour and is rejected.
2. **Flag on, the project has a decodable profile:** `use`. The models are the profile's (class entries replace, section 1); the credential is the profile's source; the host contributes only the HOW for that reference (launcher, store path, endpoint), after the host checks of section 2.
3. **Flag on, the project has no profile:** `legacy` if the host names `default_launcher`, today's behaviour with the launcher as DATA; otherwise `refuse noCredential`. **A project that names no credential gets none**: it is not handed the host's shared scope by default, and never a neighbour's.
4. **Flag on, the profile does not decode:** `refuse (profileUndecodable key)`.

**What `use` builds, from the resolved value** (the slices put each in `spec/`):

- **The agent's environment** is `WorkEnv.agentEnv` with the model chain taken from the resolved profile: `Profile.model` is the resolved `routeDefault` class's model, and the `Route` the router returns is built from the project's entry for the class it chose (same order of members, `route_model_wins` still the rule: a later member wins). Two additions: `LUNG_PROVIDER` is the profile's `kind` (the constant `openrouter` of `seamsWith` goes), and for a `login` or `broker` source one member is added, **the path of the credential file** (a reference; never a value). The host's `agent_env` is admitted as today **minus any key the provider's descriptor lists as a credential key**, so a host-wide setting can never carry a secret into a profiled project's agent (`env_no_credential_key`).
- **The launch string** is `"env " ++ members ++ tail` with the **tail as data**: for `scope` it is the binding's launcher, rendered as single-space-joined words after a leading space; for `login` and `broker` it is empty (there is no launcher: the credential arrives by file). `WorkLaunch.tail` stops being a constant: it becomes `tailOf delivery`, the legacy tail is `tailOf (legacy default_launcher)`, and the constant is deleted at the contract step (expand, migrate, contract: the hosts first gain `default_launcher`, then the flag-off path is deleted at zero references).
- **The allowance id** goes to the 0071 ledger as the run's account, so a run's draws, reservations and settlement are on its project's own ledger and no other.
- **The journal's first record** gets the project, the charter's version and the whole profile (it holds references and names, never a value), as `lung-agent limits` records the limits.

**A failed fetch is not a silent fallback.** If the scope's launcher fails to start, a login is expired, or a broker cannot mint, the run ends with the existing infrastructure kind `noAccess` (retried once by `lung-queue blocks --requeue`, `docs/limits.md`); it never falls back to another scope.

## 4. Isolation: the theorems to be proved

A note on the model, because "key X is not in environment Y" needs something to be a key. In `spec/` a credential is **not a string**; it is a *secret name* that a scope holds: `holds : ScopeRef -> List SecretName`, and a launch **exposes** the names of its tail's scope. What is proved is therefore about which scope a launch uses and which names a scope may hold; the connection to bytes in a process is the boundary (the secret store's own access control, the jail), named in "What is not proved".

| # | Statement | Module | Non-vacuity witness |
|---|---|---|---|
| I1 | **`resolve_reads_only_own`** (noninterference): `resolve` reads only the project's own charter field, the host's flag, `repos`, `default_launcher` and the binding of the reference **that charter names**. If two inputs agree on those, the resolutions are equal: changing any other project's charter or any other binding changes nothing | `ProviderResolve` | a concrete pair of inputs that differ in a neighbour's charter and binding, with equal `resolve` for the project; and a pair that differ in the project's own binding, with different `resolve` |
| I2 | **`scope_is_projects_own`**: if `resolve ... = use r` and the source is `scope`, the scope's binding has `project = p` and `p`'s charter names that reference; and with the hypothesis `Disjoint holds` (no two scopes of different projects hold the same secret name) the names exposed to `p`'s launch are not exposed to any other project's launch. `Disjoint holds` is a hypothesis the OWNER makes true (section 5) and the preflight of section 5 checks | `ProviderResolve` | an example with two projects, two scopes, and exposed names disjoint; an example where the hypothesis fails (a shared name), so the theorem says nothing there: the check in section 5 is what refuses it |
| I3 | **`none_refused`**: a project whose resolution input has no credential (no decodable profile with a credential, and, flag on, no `default_launcher`) never resolves to `use` or `legacy`: it resolves to `refuse` (**a project that names no credential gets none; it is refused at claim, never handed a neighbour's**). Dual: `use` implies a credential is named | `ProviderResolve` | a profile with the credential field absent that does not decode; an unprofiled project on a flag-on host with no default, refused |
| I4 | **`host_only_declines`**: for a profiled project, if the resolution is `use r`, then `r`'s models, defaults, kind, source kind, reference and allowance equal the charter's, **whatever the host's data is**; the host's data appears only in the HOW (launcher, path, endpoint). Any host-side disagreement resolves to `decline` | `ProviderResolve` | two hosts with different bindings and the same charter give equal models; a host with the wrong kind declines |
| I5 | **`class_entry_replaces`**: for each class, the resolved reasoning and cache words are the project's entry's, else the project's defaults', else none; a word of the host's `classes` registry is never in the result for a profiled project | `ProviderResolve` | a host registry whose class says `breakpoint` and a project entry that names none: the result has no cache member |
| I6 | **`env_no_credential_key`**: no member of `agentEnvWith r i` (including every admitted host `agent_env` entry) has a key listed in the provider descriptor's credential keys. A credential reaches an agent only through the launcher's injection or the file path, never through the environment members | `ProviderEnv` | a host `agent_env` that names a credential key and is dropped; one that names `LUNG_REASONING` and is kept |
| I7 | **`tail_only_in_launch`**: the tail (the launcher) is part of the string of exactly one member, `LUNG_TASK_LAUNCH`; and `launch_prefix_suffix_tail`: the launch starts with `env ` and ends with `tailOf delivery`. So the prep, the build and the orchestrator (not started through that member) never run inside the project's scope; only the agent core is (`scripts/task` consumes `LUNG_TASK_LAUNCH`) | `ProviderLaunch` | `launch [] (tailOf (scope [..]))` with its decided value; a `login` source with an empty tail |
| I8 | **`tool_env_no_credential`**: the environment a shell tool runs with, `Jail`'s function of the agent's environment, holds no credential key and no credential-file path. **To be proved over `Jail.lean`'s own function**: if it is an allow-list, the theorem is its corollary with the descriptor's keys; if it is a deny-list, slice 5 lands the allow-list first (see "What I doubt", 1) | `ProviderEnv` (or `Jail`) | a tool environment derived from an agent environment that carries the file path: the path is absent |
| I9 | **`allowance_one_per_credential`**: `Fleet.wellFormed` holds only if a credential reference appears in one charter and an allowance id with one reference. So one ledger is one key's, and no project can draw on another's | `ProviderProfile` | two charters sharing a reference are refused; two with distinct references and ids are well formed |
| I10 | **`broker_limit_eq_reservation`** and **`broker_request_is_own`** (section 6): the limit of a minted key is the item's reservation in the allowance's unit, and the mint request names this project, this run and this allowance, never another's | `BrokerMint` | a mint request built from a resolved broker source, decided |

**The runtime must enforce what the theorems say** (AGENTS.md: "A guard that exists only as a theorem does not count until the runtime enforces it at the process boundary and Tier 1 checks it"): one test of the product binary, `scripts/test_provider_isolation.sh` (it **adds a script file, so it deletes one**: the mock worker's members and the test for them, `LUNG_API_KEY`/`LUNG_MODEL=mock`, which `WorkEnv.lean` says this function does not carry, are the one that goes; confirmed at slice 8), runs `lung-work` against the mock provider for two projects with two mock scopes whose launchers write a marker, and checks, as typed exit data and never by reading log prose, that (a) each launch started inside its own project's scope only, (b) a tool run in the jail sees neither scope's names, (c) a project with no credential never started.

## 5. Least privilege for the credentials themselves

1. **A scope holds ONLY the runtime key.** For each project the owner makes ONE secret scope (for example a `runtime` config of that project's secret project) that holds exactly the names the provider's descriptor lists as credential keys: one provider key, **with its own spend limit at the provider, its own reset and an expiry**. It never holds the provisioning configuration: not the management key that creates keys, not a database password, not a deploy token, not a neighbour's key, not the pool's password. The provisioning material lives in a **different** scope that no host reads (the owner's, or the broker's in the cloud).
2. **The host checks it, with a typed fact and no judgment.** The binding's `names` port prints the scope's secret NAMES (never values). `ScopeMinimal.scopeOk names kind` is true exactly when `names` is a permutation of the descriptor's credential keys (`scopeOk_iff_exact`; `scopeOk_rejects_extra`: one extra name makes it false). It runs where `resolve` runs; a failing check is `decline scopeNotMinimal`. Today's shared scope would fail this check by design: it holds more than one project's key, which is the very thing this decision ends.
3. **A host is granted read access to exactly the scopes of the projects it serves, and no others.** The profile's `repos` says which projects a host serves. The owner gives each host a read-only access token for the secret store whose access list is the runtime scopes of **those** projects, nothing else, no write, no provisioning scope. The host profile is checked when it is read (`HostCredentials.WellFormed`): every `credentials.<ref>.project` is in the host's `repos` (`binding_project_in_repos`: a host cannot be bound to a project it does not serve), and every project of `repos` that has a profile on a flag-on host has a binding or the host simply declines its items. The spec cannot see the secret store's access list: that is the store's control, an owner step, and the negative probe in "Owner-side steps" (a launch for a scope outside the host's grant must FAIL) is how the owner confirms it once per grant. The token that lets a host reach the secret store is read by the harness user and never mounted into the jail.
4. **Rotation.** The project's key is rotated by the owner (or, in the cloud, never: the key is per run, below): create the new key with its limit and expiry, write it into the project's runtime scope **under the same names**, wait, revoke the old one. A running item holds the old key until it ends, so the old key stays valid for the longest item, `orchestrate_wall_s` (21600 s by default, `docs/limits.md`), before it is revoked; the next claim launches under the new key, because the key is fetched at each launch and cached nowhere in lung. Nothing in lung has to change at a rotation, and there is no lung-side credential to update. A key that expires without rotation makes the next calls fail as the provider's refusal; the run ends in the existing typed block and items of a project whose calls are refused need a person (`noAccess` is retried once, then waits for one). A login's refresh is the provider's; an expired login is `decline loginUnavailable` (the store records its expiry as typed data), so a host does not claim an item it cannot pay for. The **per-host access token** (point 3) is rotated the same way, per host, and with it only that host's reach changes.
5. **Nothing secret in the repository, the charter, a profile or a log.** A profile and a charter hold references, names and paths; the journal's first record holds the profile and so holds no secret; `LUNG_TASK_LAUNCH` (a member of the run's environment, and so in the run record) holds the launcher's words and so holds no secret: a launcher that needs a token reads it from a file or from the harness's own environment, not from its words (a word that looks like a value is the owner's mistake: the preflight cannot tell and does not try to guess by shape).

## 6. How the same data serves the cloud (0070)

0070 says an agent's sandbox never holds a long-lived secret, and amendment 2 says the credential broker (a Worker) holds the provider's MANAGEMENT key and creates, per run, an API key with `limit`, `limit_reset` and an expiry, named by the run id, revoked when the run ends. That is the third `CredentialSource`:

- A cloud project's charter says `credential: {"source": "broker", "ref": "<project>"}`. The reference names the broker's entry for the project (which workspace its keys are created in, so a per-project key stays per project). The host data of a cloud worker is the same `credentials.<ref>.broker = {endpoint, identity}`: the worker image's own configuration says where the broker is and which run identity it presents. The same `resolve` produces the same `use` value; only the `HOW` differs, which is the point of the split.
- **At the claim** the allowance reserves the item's worst case (0071: the item's fuse in the allowance's unit). **At the launch** the harness, which is outside the agent and outside the jail, calls the broker with `MintRequest {project, run, allowance id, limit, expires-by}`, where `limit` **is the reservation** (`broker_limit_eq_reservation`): the provider then enforces at the key what the ledger reserved, a runaway cannot spend past the reservation even if lung's own fuse were wrong (0071's two witnesses: the provider's number and ours). The key is written to the run's 0600 file; the agent's member is the file's path (`file` delivery, as a login); **the tail is empty**.
- **At the end** of the run, and on every end the reaper can see (a lapsed lease, `lung.reap`; V8 of 0070), the key is revoked. `endRevokes` is the function in `spec/` from a run's end events to the revoke it requires, with the theorem that every end path of the run's life-cycle has one (`revoke_total`); the broker's own expiry is the backstop, not the mechanism. A broker that cannot be reached or refuses is the typed infrastructure block `noAccess`, never a fallback to a shared key.
- **Local fleet and cloud are one abstraction.** `scope` is the case where the key is long-lived and the host's operator keeps it; `login` is the case where a person's subscription is the key; `broker` is the case where a key is made for one run. The environment builder, the launch builder, the allowance, the isolation theorems and the profile are the same; only `Delivery` (injection or file) and the HOW differ. A local fleet may adopt a broker later for the same reason as the cloud (no long-lived key on any host); that is a choice for the owner and costs the broker.

## 7. The slices

Spec first, unwired (no `impl/` imports them), each one landing of about 150 lines, each theorem with a non-vacuity witness (`decide`/`simp`) beside it; wiring last, behind the flag, default OFF. Under 0062, a model profile and a credential reference are **product-specific** (this fleet's own choices) but the allowance is general and is 0071's, depended on and not duplicated; if `docs/plan/70-components.md` already names a home for a provider-profile type, depend on it (I did not read it).

1. **`spec/LungSpec/ProviderProfile.lean`**: the types of section 1 (`ProviderKind`, `Ref` with its charset, `ClassEntry`, `ProjectModels`, `Defaults`, `CredentialSource`, `ProviderProfile`), the decoder from the JSON of the charter field by its grammar (a refusal names the key), `WellFormed`, `Fleet.wellFormed`. Theorems: `decode_requires_credential` (no credential: no decode), `ref_charset` (an accepted reference has only the safe characters), `allowance_one_per_credential` (I9), `class_entry_total` (each of the three classes resolves). Witnesses: the example block above decodes; a missing credential is refused; two charters on one reference are refused.
2. **`spec/LungSpec/HostCredentials.lean`**: the host side (`default_launcher`, `credentials`, the flag), its decoder and `WellFormed`. Theorems: `launcher_words_safe` (every word accepted is in the safe set, so rendering adds no metacharacter), `binding_project_in_repos`, `flag_absent_off` (a profile with no key is flag off). Witnesses: a binding for a project not in `repos` is refused; a launcher word with a space is refused.
3. **`spec/LungSpec/ProviderResolve.lean`**: `resolve`, `Resolution`, `Decline`, `Refusal`, the class-entry replacement. Theorems: I1 to I5, plus `resolve_off` (flag off: `legacy` for every charter) and `resolve_deterministic` (a function of its arguments, no clock, no store). Witnesses as in the table, plus one per decline reason.
4. **`spec/LungSpec/ProviderLaunch.lean`**: `Delivery` (`inject launcher | file path | legacy launcher`), `tailOf`, `launchWith` over a tail, the provider seam. Theorems: `launch_prefix_suffix_tail` (the generalisation of `WorkLaunch.launch_prefix_suffix`), **`legacy_tail_eq`** (`tailOf (legacy ["doppler","run","-p","fleet","-c","dev_work","--"]) = WorkLaunch.tail`: the byte-for-byte equality the compatibility rests on), `launch_legacy_eq` (`launch` over the legacy tail equals `WorkLaunch.launch`), `tail_only_in_launch` (I7), `file_delivery_tail_empty`, `seams_provider` (the `LUNG_PROVIDER` seam is the profile's kind; the legacy kind spells today's value). Witnesses: the two existing `example`s of `launch` hold through the new function.
5. **`spec/LungSpec/ProviderEnv.lean`**: `agentEnvWith (r : ResolvedProvider) (i : Input)`, the credential-key filter on the admitted host `agent_env`, and (first, by reading `Jail.lean`) `toolEnv` of the jail. Theorems: **`profile_absent_unchanged`** (`agentEnvWith (legacy) i = WorkEnv.agentEnv i` for all `i`: the vector equivalence, and every existing `WorkEnv` theorem is untouched), `env_no_credential_key` (I6), `route_model_from_project` (`route_model_wins` for the project's entry), `env_depends_only_on_own` (corollary of I1), `tool_env_no_credential` (I8). Witnesses: with its own `agent_env` carrying a credential key, the key is dropped and the other settings survive.
6. **`spec/LungSpec/ScopeMinimal.lean`**: `scopeOk`. Theorems: `scopeOk_iff_exact`, `scopeOk_rejects_extra`, `scopeOk_rejects_missing` (a scope without the runtime key is not usable either). Witnesses: the exact scope, a scope with one extra name, an empty scope.
7. **`spec/LungSpec/BrokerMint.lean`** (after 0071's `Allowance` and `AllowanceLedger`, whose `Amount` and reservation it uses; if they have not landed, this slice waits): `MintRequest`, `mintRequestOf`, `endRevokes`. Theorems: I10, `minted_named_by_run`, `revoke_total`. Optional in this slice, only if the owner wants it: the typed view facts `budgetExceedsGrant` and `unservable` (hosts publish the NAMES of their references) as `FleetView` alerts. Witnesses decided.
8. **Wiring, each its own landing, every key absent = today byte for byte, and the flag defaults off:**
   - **W1 the charter reader**: `Charter` carries `provider` as `Option (Except Refusal ProviderProfile)` (expand). **This lands before any charter carries the block**: otherwise one charter with the field could refuse the whole view (`docs/pool-hosts.md`) on every host that has not rolled. No charter is edited in W1.
   - **W2 the host reader**: `provider_profiles`, `default_launcher` and `credentials` (refusals name the key; nothing defaulted).
   - **W3 `lung-work`**: resolves first, builds the environment, the launch and the seams from `ProviderEnv` and `ProviderLaunch`, delivers `file` credentials (a 0600 file under the scratch, deleted at the end), and writes the profile into the journal's first record. The constant `WorkLaunch.tail` and the constant `LUNG_PROVIDER` are deleted here when no flag-off path references them (contract), after every host has `default_launcher`.
   - **W4 `lung-dispatch tick`**: the decline reasons join `DispatchHostRead` as reasons NOT to claim (as `reserveOk`), and `refuse` finishes the item once.
   - **W5 the scope preflight port** (the `names` command) and its conformance suite; **W6 the broker port**, its conformance suite and its trust-ledger entry (`docs/trust-boundary.md`, the keys of `docs/verified-map.md`).
   - **W7 documents**: the host keys in `docs/pool-hosts.md`; `docs/limits.md` gets **no new row** (nothing here is a limit: a refusal, a decline and a typed fact are not a cap; the only numbers are the provider's own limits on the project's key, named in section 5, and the 6-hour overlap, which is the item's own wall); `docs/verified-map.md`.
   - **W8 the boundary test** of section 4, and the **migration** (the owner's, below): first a pilot project with the flag on one host, then more.
9. **What is deleted** (nothing is added without deleting something): `WorkLaunch.tail` and the `openrouter` seam constant (W3), the host-wide `model` key after the last unprofiled project is migrated (kept until then; expand-and-contract), the shared `dev_work` scope's provider keys (owner), and one script (the test above names it).

## 8. What the owner does, step by step, with its cost (not code)

Nothing in this list is done by an agent: it needs the owner's accounts, and the provisioning scope is deliberately out of every host's and agent's reach.

| # | Step | Cost |
|---|---|---|
| 1 | Choose, per project: the provider kind, the three class models, `routeDefault`, the defaults, the credential source, the allowance (the key's spend limit and its period). The first project is a pilot | the owner's decisions; no money |
| 2 | **Create each project's runtime key** at its provider: named for the project, with a spend limit (this limit is the allowance's grant and the real ceiling on what a bug or a leak can spend), a reset period and an expiry. Optionally a workspace per project at the provider so the provider's own telemetry separates projects (0070 amendment 2) | minutes per project; the limit you set is the maximum a leaked key can ever spend before it is revoked. I have not verified what any provider charges for keys or workspaces |
| 3 | **Create each project's secret scope** holding ONLY that key (and the provisioning scope separately, readable by no host) | minutes per project; whatever the secret store's plan costs per project or config (not verified) |
| 4 | **Grant each host read access to exactly its projects' scopes**: one read-only token per host whose access list is the runtime scopes of the projects in that host's `repos`, nothing more; keep the token where only the harness user reads it. **Then the negative probe**: from that host, run the launcher for a scope outside the grant; it must fail | per host a few minutes; each time a project is added to a host's `repos` the grant is extended by hand (the host profile's well-formedness checks the binding exists, the store's access list is the owner's); with 5 hosts, 5 tokens to rotate |
| 5 | **A subscription login** (a `login` source): log in once per project on each host that will serve it, keep the store (mode 0600, outside the worker's scratch and the jail), record its path in `credentials.<ref>.login`. The login is a person's account: whether the account's terms allow a fleet's calls, and what the shared quota is, are the owner's to check, not lung's. The same login on several hosts needs a rule for concurrent refresh (a refresh by one host can invalidate another's token); the safe case is one host per login, which the `project`-bound binding enforces | the subscription fee; one login per host-project pair; an open design point (section "What I doubt", 3) |
| 6 | **Write the host profile** on each host: `credentials`, `default_launcher` (today's tail as data), then the flag. Roll it as `docs/pool-hosts.md` "Rolling a host": drain, sync and build, copy the binaries, set the keys, restart the loop | one drain per host; the flag turns on last, per host, and **a project's charter block only after every host that serves it has the binary** (a host not yet rolled runs the project under the shared scope: that is today's behaviour, not a regression, and the pilot's key is simply unused there) |
| 7 | **Edit the charter** of the pilot project (`provider`) and land it; the owner is asked because a charter edit is one of the things an agent may not do alone (0053 and 0070 A.2: editing the charter always asks) | one change |
| 8 | **The calendar of rotation** (section 5): a key expiry per project and per-host token expiry; who is reminded is the owner's; rotation is a step of the owner each period | minutes per project per period |
| 9 | **After the last project is migrated:** remove the provider keys from the shared scope, and audit what else it holds (I did not see its contents) | minutes; the audit tells how far the old blast radius went |
| 10 | **Cloud** (0070): the broker Worker with its management key; per-project workspaces; the secrets store; S0 of 0070 | the broker's build and the cloud's own costs, to be priced by 0070's spike; nothing here prices them |

## What is proved, and what is not

| | proved (in `spec/`) | NOT proved (boundary, named) |
|---|---|---|
| resolution | pure; reads only the project's own data and its reference's binding; refusal when no credential is named; the host can only decline; the project's words replace the host's | that the host's clone of the charters is current; that the binding's launcher is what the operator meant |
| launch and environment | the legacy case equals today's for all inputs; no credential key among the members; the tail only in the launch; delivery by file has an empty tail | that bash runs the launch as the spec's string says (`Lung.WorkLaunchCheck` runs the real one) |
| scope | `scopeOk` is exact | that the secret store's names listing is honest; that its access control is what the owner set |
| jail | a tool environment holds no credential key or path (over the jail's own function) | that nothing else in the sandbox reads the agent core's environment (the kernel and the sandbox) |
| cloud | the mint's limit is the reservation, the request is the project's own, every end has a revoke | that the broker applies the limit and revokes; that the provider enforces the key's limit |
| ledger | per credential: one allowance id, one ledger (0071's theorems, not repeated) | that the provider's bill equals the ledger |

Re-read against each theorem's docstring, as AGENTS.md asks: I1 rules out a resolution that depends on a neighbour; I2 rules out two projects' launches in one scope (given the owner's disjoint scopes); I3 rules out a project with no credential running under a neighbour's or a default; I4 rules out a host changing a project's models or word; I5 rules out the host's word spelled for another model; I6 rules out a secret in the environment's members; I7 rules out the scope reaching the prep, the build or the orchestrator; I8 rules out a shell tool holding a credential; I9 rules out two ledgers on one key or two keys on one ledger; I10 rules out a minted key allowed to spend more than was reserved. None says anything about the provider.

## What I doubt (not checked; the implementing agent confirms before the work)

1. **The jail and the agent core.** I did not read `spec/LungSpec/Jail.lean`, `JailProtect.lean` or `scripts/task`. I assume the launch string is consumed by `scripts/task` (the seam is `LUNG_TASK_LAUNCH`), that the launcher's injected variables reach the agent core and not the orchestrator, prep or build, and that the shell tools run with a closed environment (allow-list). If the jail's environment is a deny-list, I8 needs the allow-list first; if the agent core's children inherit its environment, a tool could see a key that the core holds, and the core must scrub it before starting a tool (a change in the core, to be named).
2. **The charter reader.** I did not read `spec/LungSpec/Charter.lean`. I assume it decodes known keys and may refuse unknown ones; if it ignores unknown keys, W1 is a smaller change, but W1 still lands first.
3. **Subscription logins.** I did not read `Lung.Copilot` or `Lung.CopilotNet` for this page. I assume a login store with a refresh, a bearer cache, and that two writers can race; the design point (a lock or one host per login) is not settled.
4. **`classes` registry shape.** I read `docs/limits.md`'s statements about `route`, the reasoning word and `cache`, and `WorkEnv.Route`, but not `pool/README.md` or `Route*.lean`; "`ClassEntry` is exactly the type the registry entry decodes into today" is a claim to verify at slice 1, and the router and the judge's own model keys (`judge_shadow_model`, the decisions endpoint's URL and key) are not mapped here: see "Open for the owner".
5. **What the shared scope holds today** and **whether any file other than `WorkLaunch` hard-codes the scope** (the pool's `loop`, `pool/claim` residue, scripts, `Lung.WorkEnvCheck`). I read the constants named in this page only.
6. **`WorkEnv.admitted` as a second channel.** I read that any host `agent_env` key matching `LUNG_[A-Z_]+` (other than `LUNG_TASK_*`) is admitted; whether any host's profile today carries a credential key there I did not look at.
7. **Which hosts and projects** need which source: I used the owner's three examples (a project's own key, a different key and models, a subscription login); I read the charters and none carries a provider block.
8. **The cloud**: the broker is 0070's design, not built; every statement about it is the design's, not an observation.

## Open for the owner

- **Judge, router and decision-model calls.** The orchestrator's Judge and the router call the decisions endpoint with the host's URL and key, outside the agent. Recommendation: they stay HOST data (infrastructure, charged to the host's own allowance) in this decision, and a project's allowance counts only its agent core's calls; the alternative is a second `credential` per project for them, which this decision does not specify.
- **Unprofiled projects once the flag is on:** `legacy` with `default_launcher` (as written) or `refuse` (stricter, ends the shared scope at once). Recommendation: legacy during migration, then remove `default_launcher` host by host.
- **Charter edits as a protected path.** Section 2 relies on a profile edit being an owner-gated charter edit (0053) and on the host's binding being per project, so even a bad charter cannot reach a neighbour's scope. Adding `docs/charters/` to `scripts/protected-paths.txt` would also stop an agent landing one, at the price of the owner landing every charter edit; recommendation: do not (the host binding is the wall), but it is the owner's call.
- **Stamping the item with the charter's `version` at enqueue** (a host with an older clone declines until it syncs) against reading the host's clone as written. Recommendation: the clone, with the version in the journal; stamp only if skew is seen.
- **One credential per project** (as written) or a list keyed by class. *(Superseded by the 2026-11-22 Addendum: decided for several providers and an ordered route per class with fallbacks.)* Recommendation: one, until a project names the case.
- **Where the cloud's broker runs for the local fleet:** never, or as a later pilot to end long-lived keys on hosts.
- **The first pilot**: which project, which provider, and whether the first source is `scope` (the least new machinery: it needs slices 1 to 6 and W1 to W5), then `login`, then `broker`.

## Addendum 2026-11-21: pointer to 0071

The owner's answers of 2026-11-21 are recorded in 0071, "Addendum 2026-11-21: the owner's answers and what was measured". For this page: the pilot project is **lung itself**, on a **`login`** credential source (no new key; section 1 `login`, section 8 step 5), and the owner **authorises the charter edit when the pilot starts** (section 8 step 7). The class models are data: `fast` and `everyday` use the first model and `frontier` the second, `everyday` expected to change to a newer model next week (one class entry, section 1); the class `reasoning` mapping must not send `none` and should default to `low`, because reasoning is billed as output (0071, fact 4). The account is on token-based billing and every response reports its own cost, so the allowance of the pilot's credential is a money-like `credits` allowance with the `reported` cost function, not a multiplier. Nothing else on this page changes, and no charter is edited by the addendum.

## Addendum (2026-11-22): several providers, ordered routes per class with fallbacks, and per-project limits

**Documents only**: no `spec/`, `impl/`, `pool/`, `scripts/`, profile or charter changes come with this addendum. What stands above is kept; where this section differs from section 1, section 2, section 3, section 4 or section 7 above, this section is the later word. Companion design: `docs/studies/provider-profile/fallbacks.md` (the types, the failover truth table, the switch points and cache cost, the three project charter examples, the interim runbook, and the reordered slices in full).

**The owner's direction (2026-11-22).** It must NOT be the case that every host has its own provider; **every project has its own configuration**: its provider(s), its models per class, its fallbacks, and its limits. A fallback plan is needed because the whole fleet currently runs on ONE provider and ONE shared quota, so a provider outage stalls every project at once.

**The measured context.** The fleet currently runs on a token-billed subscription provider for every class and every host (the previous host profiles are kept on the hosts); an item stalled twice on a provider hang after 58 good calls (`spec/LungSpec/CallProgress.lean`, `docs/fleet-operations.md`); a provider's usage counter lags (`docs/decisions/0071-copilot-accounting.md`, 2026-11-21 addendum); each call's cost is reported in the response.

### What changes in 0072

1. **The type (`ProviderProfile`, superseding section 1's single-provider fields).**
   - `ProviderProfile` carries an **ordered list of `ProviderEntry`** (`providers : List ProviderEntry`, non-empty; each entry has an id/ref, `kind : ProviderKind`, `credential : CredentialSource`, `allowance : Allowance`, and per-provider adapter data such as endpoint/headers/descriptor).
   - **Models per class become an ordered route per class**: `Route := List RouteEntry` (non-empty for each of `fast`, `everyday`, `frontier`, plus `routeDefault : ClassName`), where each `RouteEntry` is `(providerRef, model, reasoning, cache)` (the reasoning and cache words belong to that model on that provider, falling back to `defaults`, never to a host value). The **first entry is the primary**, the rest are **fallbacks** in order. A class with an empty route is a **refusal at decode** (`emptyRoute(class)`), never a runtime guess.
   - **The project's limits are DATA** (`Limits`): the allowance grants and floors (per provider entry, 0071), the run's money fuse, and the wall budget as runaway ceilings (`docs/limits.md`). None is a constant of ours.
2. **The failover decision (pure function in `spec/`).**
   - `Failover.choose` is a total, deterministic, pure function of **typed observations per provider** (`refused`, `forbidden`, `quota`, `auth`, `overflow`, a stall that `CallProgress` judged `stuck` and the resumed session did not recover, or an unreachable route) and the **allowance state** (below its floor, exhausted, or period reset). **Never a counter and never a timer.**
   - Its output is which route entry the NEXT call or run uses (or `exhausted`, when no entry can serve). Its truth table fails toward **staying on the primary** for transient observations and moves to the next fallback only on a **typed persistent observation** or an allowance below its floor / exhausted.
   - **Recovery back to the primary** is the same pure function over fresh observations (for example, a period reset in the allowance ledger, or a probe that is a real call chosen by the function when the primary becomes eligible again—never a clock).
3. **Where the switch happens, and what it costs.**
   - **Run boundary by default**: the next claim (`resolve` / `Failover.choose`) picks the route entry from the latest observations and allowance state.
   - **Mid-run only when the current provider cannot serve** (a persistent typed failure or an exhausted allowance).
   - **What is lost and how it is recorded**: prompt cache is per provider, so the first request after a mid-run switch re-sends the whole prefix uncached; the session's journal is provider-neutral and replays, and the tool-call wire is the common one so the session continues. The switch emits a **typed record** in the journal (`provider_switch`: from, to, reason, and `cache_invalidated: true`) so the cache loss is visible in telemetry and replay.
4. **Allowances per provider and the shared ledger.**
   - Each provider entry in a project's profile has its own `Allowance` (0071) and its own shared ledger keyed by `allowance.id`. The fleet's spend against each allowance is accounted once (0071).
   - `Failover.choose` reads the allowance state: a provider whose remaining allowance is below its floor or exhausted stops being chosen **before** it fails at the provider.
5. **The host keeps only host facts (superseding section 2's host model keys).**
   - A host profile keeps only host facts: where credentials are available and how to fetch them (`credentials.<ref>`), capacity (`pressureCeil`, `memCeil`, `diskFloorGB`, `memFloorGB`, `claim_reserve_gb`, slice share), and `labels` / `repos`.
   - **Model and provider keys leave the host profile** (expand and contract: the host's `model` and `classes` keys are read ONLY for a project with no `provider` profile, behind the migration path, and deleted once every project has its profile).
   - When a host cannot serve ANY entry of a project's route for a required class (missing credential binding or host disagreement), it **declines the claim with a typed reason** (`noHostBinding`), and the item stays `ready` for a host that can.
6. **The slices, reordered.**
   - Spec first and unwired (types with ordered provider list and ordered class routes; `Failover` decision and proofs—never choosing a provider below its floor, staying on primary for transient observations, total deterministic function, single-provider equivalence—each with a non-vacuity witness), then the readers (`ProviderProfile`, `HostCredentials`), then the wiring behind a default-off flag with its exit criterion, then migrating the hosts' model keys into project charters one project at a time (**lung first**). Detailed breakdown and deletions are in `docs/studies/provider-profile/fallbacks.md`.
