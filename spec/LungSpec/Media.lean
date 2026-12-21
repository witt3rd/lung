module

public import VbmLlm.OpenAI.Request

/-! # Multimodal image input contract (`LungSpec.Media`)

Pure, total specification for multimodal image attachments (JPEG, PNG, WebP, GIF):
* **Magic-byte & MIME validation (`ImageMime`, `detectMagic`, `validateImageBytes`, `validateBase64Image`)**:
  enforces supported formats (`image/jpeg`, `image/png`, `image/webp`, `image/gif`) and a 20 MiB raw
  size ceiling (`maxImageBytes`) protecting machine RAM and HTTP transport (`docs/limits.md`).
* **Out-of-line journal hygiene (`ImageRef`, `marker`, `extractImageRefs`)**:
  journals store only a compact ~80-byte reference marker (`[image: <name> (<mime>, sha256:<hash>, detail:<detail>)]`)
  while raw bytes live in `<journal>.media/<sha256>.<ext>` — never bloating JSONL journals with multi-MB base64.
* **Prefix-invariant latest-turn hydration (`expandLatestTurn`)**:
  text-only turns are definitionally untouched (`expandLatestTurn_no_markers`), preserving byte-for-byte
  `PrefixInvariance`. Only trailing user/tool messages after the last assistant turn hydrate `ContentPart.imageUrl`;
  older turns stay as compact text placeholders so multi-turn sessions never re-send stale image payloads. -/

@[expose] public section

namespace LungSpec.Media

open VbmLlm.OpenAI

/-- Raw image size ceiling: 20 MiB (protects host RAM and HTTP transport; `docs/limits.md`). -/
def maxImageBytes : Nat := 20 * 1024 * 1024

/-- Supported multimodal image MIME types. -/
inductive ImageMime where
  | jpeg
  | png
  | webp
  | gif
  deriving DecidableEq, Repr, Inhabited

namespace ImageMime

def toMimeString : ImageMime → String
  | .jpeg => "image/jpeg"
  | .png  => "image/png"
  | .webp => "image/webp"
  | .gif  => "image/gif"

def toExt : ImageMime → String
  | .jpeg => "jpg"
  | .png  => "png"
  | .webp => "webp"
  | .gif  => "gif"

def ofMimeString? : String → Option ImageMime
  | "image/jpeg" => some .jpeg
  | "image/jpg"  => some .jpeg
  | "image/png"  => some .png
  | "image/webp" => some .webp
  | "image/gif"  => some .gif
  | _ => none

theorem ofMimeString?_toMimeString (m : ImageMime) :
    ofMimeString? m.toMimeString = some m := by
  cases m <;> rfl

end ImageMime

/-- Detect image format from magic header bytes (JPEG, PNG, GIF, WebP). -/
def detectMagic (bs : ByteArray) : Option ImageMime :=
  if bs.size ≥ 3 && bs.get! 0 == 0xFF && bs.get! 1 == 0xD8 && bs.get! 2 == 0xFF then
    some .jpeg
  else if bs.size ≥ 8 && bs.get! 0 == 0x89 && bs.get! 1 == 0x50 && bs.get! 2 == 0x4E && bs.get! 3 == 0x47
       && bs.get! 4 == 0x0D && bs.get! 5 == 0x0A && bs.get! 6 == 0x1A && bs.get! 7 == 0x0A then
    some .png
  else if bs.size ≥ 4 && bs.get! 0 == 0x47 && bs.get! 1 == 0x49 && bs.get! 2 == 0x46 && bs.get! 3 == 0x38 then
    some .gif
  else if bs.size ≥ 12 && bs.get! 0 == 0x52 && bs.get! 1 == 0x49 && bs.get! 2 == 0x46 && bs.get! 3 == 0x46
       && bs.get! 8 == 0x57 && bs.get! 9 == 0x45 && bs.get! 10 == 0x42 && bs.get! 11 == 0x50 then
    some .webp
  else
    none

/-- Validate raw image bytes fail-closed: non-empty, `<= 20 MiB`, and valid JPEG/PNG/WebP/GIF magic header. -/
def validateImageBytes (bs : ByteArray) : Except String ImageMime :=
  if bs.size == 0 then
    .error "image is empty (0 bytes)"
  else if bs.size > maxImageBytes then
    .error s!"image exceeds {maxImageBytes} byte limit ({bs.size} bytes)"
  else
    match detectMagic bs with
    | some m => .ok m
    | none => .error "unsupported image format (expected JPEG, PNG, WebP, or GIF)"

/-- Validate a base64-encoded image (e.g. ACP `ContentBlock.image`) fail-closed on MIME and size. -/
def validateBase64Image (mimeStr b64 : String) : Except String ImageMime :=
  match ImageMime.ofMimeString? mimeStr with
  | none => .error s!"unsupported image MIME type: {mimeStr} (expected image/jpeg, image/png, image/webp, or image/gif)"
  | some m =>
    if b64.isEmpty then
      .error "image base64 data is empty"
    else if (b64.length * 3) / 4 > maxImageBytes then
      .error s!"image exceeds {maxImageBytes} byte limit"
    else
      .ok m

theorem validateImageBytes_oversized (bs : ByteArray) (h : bs.size > maxImageBytes) :
    (validateImageBytes bs).isOk = false := by
  have hne : (bs.size == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    have : 0 < bs.size := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    omega
  simp [validateImageBytes, hne, h, Except.isOk, Except.toBool]

theorem validateBase64Image_unsupported (mime b64 : String) (h : ImageMime.ofMimeString? mime = none) :
    (validateBase64Image mime b64).isOk = false := by
  simp [validateBase64Image, h, Except.isOk, Except.toBool]

/-- RFC 4648 base64 alphabet table. -/
def b64Chars : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def b64Char (idx : Nat) : Char :=
  b64Chars.getD (idx % 64) 'A'

/-- Pure total RFC 4648 base64 encoder over `ByteArray`. -/
def encodeBase64 (bs : ByteArray) : String := Id.run do
  let n := bs.size
  let mut out : Array Char := Array.mkEmpty (((n + 2) / 3) * 4)
  let mut i : Nat := 0
  while i < n do
    let b0 := (bs.get! i).toNat
    let has1 := i + 1 < n
    let has2 := i + 2 < n
    let b1 := if has1 then (bs.get! (i + 1)).toNat else 0
    let b2 := if has2 then (bs.get! (i + 2)).toNat else 0
    let triple := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
    out := out.push (b64Char ((triple >>> 18) &&& 0x3F))
    out := out.push (b64Char ((triple >>> 12) &&& 0x3F))
    out := out.push (if has1 then b64Char ((triple >>> 6) &&& 0x3F) else '=')
    out := out.push (if has2 then b64Char (triple &&& 0x3F) else '=')
    i := i + 3
  String.ofList out.toList

/-- Format an RFC 2397 `data:` URL for an image. -/
def dataUrl (mime : ImageMime) (b64 : String) : String :=
  s!"data:{mime.toMimeString};base64,{b64}"

/-- Compact out-of-line reference to an image stored in `<journal>.media/<sha256>.<ext>`. -/
structure ImageRef where
  name   : String
  mime   : ImageMime
  sha256 : String
  detail : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Compact single-line marker stored in journals and kept as placeholder on older compacted turns. -/
def marker (r : ImageRef) : String :=
  s!"[image: {r.name} ({r.mime.toMimeString}, sha256:{r.sha256}, detail:{r.detail.getD "auto"})]"

/-- Relative filename inside `<journal>.media/` for an `ImageRef`. -/
def sidecarFileName (r : ImageRef) : String :=
  s!"{r.sha256}.{r.mime.toExt}"

/-- Parse a single `[image: <name> (<mime>, sha256:<hash>, detail:<detail>)]` line into an `ImageRef`. -/
def parseMarkerLine (line : String) : Option ImageRef :=
  if !line.startsWith "[image: " || !line.endsWith ")]" then none
  else
    let inner := ((line.drop 8).dropEnd 2).toString
    match inner.splitOn " (" with
    | [name, metaPart] =>
      match metaPart.splitOn ", " with
      | [mimeStr, hashPart, detailPart] =>
        if !hashPart.startsWith "sha256:" || !detailPart.startsWith "detail:" then none
        else
          match ImageMime.ofMimeString? mimeStr with
          | none => none
          | some mime =>
            let sha := (hashPart.drop 7).toString
            let det := (detailPart.drop 7).toString
            if sha.isEmpty then none
            else some { name, mime, sha256 := sha, detail := if det.isEmpty then none else some det }
      | _ => none
    | _ => none

/-- Extract all valid `ImageRef` markers from a message string (scanning line by line). -/
def extractImageRefs (text : String) : List ImageRef :=
  (text.splitOn "\n").filterMap (fun ln => parseMarkerLine ln.trimAscii.toString)

/-- Index of the last `.user` message in `msgs` (`none` if no user turn yet). -/
def lastUserIdx (msgs : List RequestMessage) : Option Nat :=
  let rec go (i : Nat) (acc : Option Nat) : List RequestMessage → Option Nat
    | [] => acc
    | .user _ :: rest => go (i + 1) (some i) rest
    | .userParts _ :: rest => go (i + 1) (some i) rest
    | _ :: rest => go (i + 1) acc rest
  go 0 none msgs

/-- Hydrate `ContentPart.imageUrl` from `cutoff?` (or `0` when `none`) onward, across all tool-call
    rounds of that turn. Prior messages stay as compact text placeholders so old images are never
    re-sent forever, and text-only messages are left untouched byte-for-byte
    (`expandLatestTurnWith_none_resolver`), keeping prompt-cache prefix invariance intact. -/
def expandLatestTurnWith (resolve : ImageRef → Option String) (cutoff? : Option Nat) (msgs : List RequestMessage) : List RequestMessage :=
  let cutoff : Nat := cutoff?.getD 0
  let rec go (i : Nat) (toolImgs : List ContentPart) : List RequestMessage → List RequestMessage
    | [] =>
      if toolImgs.isEmpty then []
      else [.userParts (.text "[attached image(s) from tool output]" :: toolImgs)]
    | m :: rest =>
      if i < cutoff then
        m :: go (i + 1) toolImgs rest
      else
        match m with
        | .user t =>
          let refs := extractImageRefs t
          let parts := refs.filterMap fun r =>
            (resolve r).map fun b64 => ContentPart.imageUrl (dataUrl r.mime b64) r.detail
          let m' := if parts.isEmpty then .user t else .userParts (.text t :: parts)
          m' :: go (i + 1) toolImgs rest
        | .tool cid t =>
          let refs := extractImageRefs t
          let parts := refs.filterMap fun r =>
            (resolve r).map fun b64 => ContentPart.imageUrl (dataUrl r.mime b64) r.detail
          .tool cid t :: go (i + 1) (toolImgs ++ parts) rest
        | other =>
          other :: go (i + 1) toolImgs rest
  go 0 [] msgs

/-- Hydrate `ContentPart.imageUrl` for the current user turn (from the most recent `.user` message
    onward, across all tool-call rounds of that turn). -/
def expandLatestTurn (resolve : ImageRef → Option String) (msgs : List RequestMessage) : List RequestMessage :=
  expandLatestTurnWith resolve (lastUserIdx msgs) msgs

/-- **Prefix invariance for text-only turns:** when `resolve` returns `none` (or no markers exist),
    `expandLatestTurnWith` is the exact identity on `msgs` for any `cutoff?`. -/
theorem expandLatestTurnWith_none_resolver (cutoff? : Option Nat) (msgs : List RequestMessage) :
    expandLatestTurnWith (fun _ => none) cutoff? msgs = msgs := by
  unfold expandLatestTurnWith
  suffices ∀ (cutoff i : Nat) (ms : List RequestMessage),
      expandLatestTurnWith.go (fun _ => none) cutoff i [] ms = ms by
    exact this _ 0 msgs
  intro cutoff i ms
  induction ms generalizing i with
  | nil => rfl
  | cons m rest ih =>
    unfold expandLatestTurnWith.go
    split
    · exact congrArg (m :: ·) (ih (i + 1))
    · cases m with
      | user t =>
        have h : (extractImageRefs t).filterMap (fun _ => (none : Option ContentPart)) = [] := by
          induction (extractImageRefs t) with
          | nil => rfl
          | cons _ _ ih2 => simp [List.filterMap, ih2]
        simp [h, ih (i + 1)]
      | tool cid t =>
        have h : (extractImageRefs t).filterMap (fun _ => (none : Option ContentPart)) = [] := by
          induction (extractImageRefs t) with
          | nil => rfl
          | cons _ _ ih2 => simp [List.filterMap, ih2]
        simp [h, ih (i + 1)]
      | system _ => exact congrArg _ (ih (i + 1))
      | developer _ => exact congrArg _ (ih (i + 1))
      | userParts _ => exact congrArg _ (ih (i + 1))
      | assistant _ _ => exact congrArg _ (ih (i + 1))

/-- **Prefix invariance for text-only turns:** when `resolve` returns `none` (or no markers exist),
    `expandLatestTurn` is the exact identity on `msgs`. -/
theorem expandLatestTurn_none_resolver (msgs : List RequestMessage) :
    expandLatestTurn (fun _ => none) msgs = msgs :=
  expandLatestTurnWith_none_resolver (lastUserIdx msgs) msgs

/-! ## Non-vacuity witnesses -/

example : detectMagic (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xE0]) = some .jpeg := by decide
example : detectMagic (ByteArray.mk #[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]) = some .png := by decide
example : detectMagic (ByteArray.mk #[0x47, 0x49, 0x46, 0x38, 0x39, 0x61]) = some .gif := by decide
example : detectMagic (ByteArray.mk #[0x00, 0x01, 0x02, 0x03]) = none := by decide
example : (validateBase64Image "application/pdf" "AAAA").isOk = false := by decide
example : (validateBase64Image "image/jpeg" "/9j/").isOk = true := by decide


/-- Non-vacuity witness: `lastUserIdx` points to the current user message across tool-call rounds
    (so Turn 1's `--image` stays hydrated after `[python]` tool calls while prior user turns stay collapsed). -/
example :
    lastUserIdx
      [ .user "old", .assistant (some "ok") [], .user "cur",
        .assistant none [⟨"c1", "python", "{}"⟩], .tool "c1" "done" ] = some 2 := rfl

end LungSpec.Media

end
