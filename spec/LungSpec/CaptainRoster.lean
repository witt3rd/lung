import LungSpec.IdentityDb

/-! Read-only project discovery. Decision 0028 separates expertise from identity.
    The SQL boundary authenticates the session and filters candidates; only
    rebuild public fields here, never forward an opaque envelope. -/
namespace LungSpec.CaptainRoster
open LeanJson.Compat

def query (session : String) : String × List (String × String) :=
  ("select lung_engagement.specialists(:'session')", [("session",session)])

structure Profile where
  name : String
  route : String
  version : Nat

def Profile.publicView (p : Profile) : Json :=
  Json.mkObj [("name", .str p.name), ("class", .str p.route), ("version", toJson p.version)]

def profile (j : Json) : Option Profile :=
  match j.getObjValAs? String "name", j.getObjValAs? String "class", j.getObjValAs? Nat "version" with
  | .ok name, .ok route, .ok version =>
    if IdentityDb.validSlug name && IdentityDb.validClass route && version > 0 then
      some ⟨name,route,version⟩ else none
  | _, _, _ => none

/-- L05, L10: profile names and classes are data, not instructions. Establishes
    only the identifier grammar and a positive revision, not launch authority. -/
theorem accepted (j : Json) (p : Profile) (h : profile j = some p) :
    IdentityDb.validSlug p.name ∧ IdentityDb.validClass p.route ∧ p.version > 0 := by
  unfold profile at h
  split at h
  · split at h
    · cases h; simp_all
    · contradiction
  · contradiction

def decode (j : Json) : Option Json := do
  let project ← (j.getObjValAs? String "project").toOption
  guard (IdentityDb.validSlug project)
  let rows ← (j.getObjValAs? (Array Json) "specialists").toOption
  let ps ← rows.mapM profile
  return Json.mkObj [("project", .str project), ("specialists", .arr (ps.map Profile.publicView))]

def read (raw : String) : Except String (Option String) := do
  if raw.isEmpty then return none
  let some j := (Json.parse raw).toOption.bind decode | throw "invalid roster"
  return some j.compress

#guard (profile (Json.mkObj [("name", .str "audit"), ("class", .str "review"), ("version", toJson 1)])).isSome
end LungSpec.CaptainRoster
