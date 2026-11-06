import LungSpec.Stored
import VbmLlm.OpenAI.Turn
/-! # What the spec renders for a context and what the pinned library's turn machine renders agree (`LungSpec.Stored.render`, decision 0015)

`LungSpec.Stored.render` decides, in the spec, what the model is shown for a context of blocks: an assistant turn that made calls, then one answer per
call in call order, each carrying the call's id; a call nobody answered shown with `noResult`; a result whose call is gone kept where it was as plain text
(`orphan_result_text`). `VbmLlm.OpenAI.render` decides the same question one level down, over a recorded conversation of `VbmLlm.Entry`, with the two
texts as a policy the consumer passes (`RenderPolicy.placeholder`, `.orphan`). The theorems say what each of them decides; they do not say the two decide
alike. This suite writes the adapter between them, **here and only here** (nothing in `impl/` imports this module: `lung-agent` executes neither the
adapter nor the comparison), and compares the two renderings over the shapes a context takes: a plain conversation, a turn with two calls both answered,
a call never answered, an orphan result before its call, the same call id answered twice (the newest wins), a turn with no text, elided blocks, and a
result that arrives after the next turn.

The comparison is on what reaches the provider: the role, the text, the calls (id, name, arguments, in order) and the id of every answer. A message one
of the two shows and the other does not, at any position, is a difference; each is printed with a one-line reason. Equal output passes.

The adapter's one decision, stated: a stored assistant envelope with no text is a turn with **no content member** (`Entry.turn none`), not a turn with an
empty string, so both sides are compared with "no text" canonical (the library leaves `content` out of the message, the spec writes `Msg.asst ""`). An
elided block is text under the role of what it replaced (`Stored.role`), its placeholder being the text — the library does not model elision, and a turn
that was elided is not a turn any more: its calls are gone with it. -/
namespace Lung.PairingCheck
open VbmLlm (Entry Role Seg)
open VbmLlm.OpenAI (RenderPolicy RequestMessage)

/-! ## The adapter: lung's blocks onto the library's entries (unwired: this module only) -/

/-- The role a block is shown under: the spec's own (`LungSpec.Stored.role`), as the library's `Role`. An elided block keeps the role of what it replaced. -/
def roleOf : LungSpec.Block → Role
  | .user .. => .user
  | .assistant _ => .assistant
  | .elided true _ => .user
  | .elided false _ => .assistant

/-- **One stored block as the entry the library's machine records**: an assistant envelope that is a turn with calls is a turn (no text is `none`), a tool
envelope is the result of the call it names, an elided block and every other block are text under their role. Decoded with `Stored.decodeAssistant` and
`Stored.decodeToolResult` — an assistant block that is not an envelope is text, never a turn. -/
def entryOf (st : Nat → String) : LungSpec.Block → Entry
  | b@(.user ..) =>
    match LungSpec.Stored.decodeToolResult (LungSpec.Stored.text st b) with
    | some (id, content) => .result id content
    | none => .text (roleOf b) (LungSpec.Stored.text st b)
  | b@(.assistant _) =>
    match LungSpec.Stored.decodeAssistant (LungSpec.Stored.text st b) with
    | some (content, calls) =>
      .turn (if content.isEmpty then none else some content)
        (calls.toList.map fun c => ⟨c.id, c.name, c.args⟩)
    | none => .text (roleOf b) (LungSpec.Stored.text st b)
  | b => .text (roleOf b) (LungSpec.Stored.text st b)

/-- The blocks of a context, as a recorded conversation. -/
def entriesOf (st : Nat → String) (bs : List LungSpec.Block) : List Entry := bs.map (entryOf st)

/-! ## The two renderings, as one comparable shape -/

/-- What the provider receives, whichever side produced it: text under a role, an assistant turn with its calls, or the answer to one call. -/
inductive Shown where
  | msg (role content : String)
  | turn (content : Option String) (calls : List (String × String × String))
  | answer (callId content : String)
  deriving DecidableEq, Repr

/-- The spec's messages; the placeholder and the orphan text are `LungSpec.Stored`'s own policy. Two canonical forms, the same on both sides: a turn with
no calls is text under the assistant role (the provider's message is the same: role and content, no `tool_calls`), and "no text" is `none`. -/
def shownSpec : List LungSpec.Stored.Msg → List Shown
  | [] => []
  | .text r c :: rest => .msg r c :: shownSpec rest
  | .asst c cs :: rest =>
    (if cs.isEmpty then .msg "assistant" c else .turn (if c.isEmpty then none else some c) (cs.toList.map fun x => (x.id, x.name, x.args))) :: shownSpec rest
  | .tool i c :: rest => .answer i c :: shownSpec rest

/-- The policy of the spec, spelled for the library: the same placeholder, the same orphan prefix. -/
def policy : RenderPolicy :=
  { placeholder := LungSpec.Stored.noResult, orphan := fun c => "[tool result] " ++ c }

/-- The library's messages, read into the same shape (the same two canonical forms). -/
def shownLib : List RequestMessage → List Shown
  | [] => []
  | m :: rest =>
    match m with
    | .system c => .msg "system" c :: shownLib rest
    | .developer c => .msg "developer" c :: shownLib rest
    | .user c => .msg "user" c :: shownLib rest
    | .assistant c cs =>
      (if cs.isEmpty then .msg "assistant" (c.getD "") else .turn c (cs.map fun x => (x.id, x.name, x.arguments))) :: shownLib rest
    | .tool i c => .answer i c :: shownLib rest

/-- What the spec shows for a context. -/
def specView (st : Nat → String) (bs : List LungSpec.Block) : List Shown := shownSpec (LungSpec.Stored.render st bs)

/-- What the library shows for a context, through the adapter and under a policy. -/
def libViewWith (p : RenderPolicy) (st : Nat → String) (bs : List LungSpec.Block) : List Shown :=
  shownLib (VbmLlm.OpenAI.render p (entriesOf st bs))

/-- What the library shows for the same context, through the adapter and under the spec's policy. -/
def libView (st : Nat → String) (bs : List LungSpec.Block) : List Shown := libViewWith policy st bs

/-! ## The differences and the pairing -/

def shownText : Shown → String
  | .msg r c => s!"text {r} {c.quote}"
  | .turn c cs => s!"turn {c} calls={cs}"
  | .answer i c => s!"answer {i.quote} {c.quote}"

/-- Why two renderings differ: every position at which they disagree, and whichever one runs out first. -/
def diffText : List Shown → List Shown → List String
  | [], [] => []
  | a :: as, b :: bs => (if a = b then [] else [s!"message: the spec shows {shownText a}, the library {shownText b}"]) ++ diffText as bs
  | a :: as, [] => (s!"the library ends sooner: the spec still shows {shownText a}") :: diffText as []
  | [], b :: bs => (s!"the spec ends sooner: the library still shows {shownText b}") :: diffText [] bs

/-- The answers of a turn's calls, in call order, at the head of a list: one `answer` per call, carrying that call's id, and no fewer. -/
def answersHead (cs : List (String × String × String)) (l : List Shown) : Bool :=
  decide (cs.length ≤ l.length) && ((l.take cs.length).zip cs).all (fun p =>
    match p.1 with
    | .answer i _ => i == p.2.1
    | _ => false)

/-- The pairing the spec proves of its own output (`LungSpec.Stored.render_paired`), read on the compared shape: text anywhere, a turn followed directly
by one answer per call, in call order, carrying its call's id, and no answer anywhere else. Fuel is the list's length: every step consumes at least one. -/
def pairedFuel : Nat → List Shown → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, .msg _ _ :: rest => pairedFuel n rest
  | _, .answer _ _ :: _ => false
  | n + 1, .turn _ cs :: rest => answersHead cs rest && pairedFuel n (rest.drop cs.length)

def pairedShown (l : List Shown) : Bool := pairedFuel (l.length + 1) l

/-! ## The cases -/

/-- One piece of a context, before the store handles are assigned: an admitted input, an assistant turn as it is stored, a tool result as it is stored, or a
block elided to a handle. -/
inductive Item where
  | said (content : String)
  | reply (content : String) (calls : List LungSpec.Stored.Call)
  | answer (id content : String)
  | elidedInput (h : Nat)
  | elidedReply (h : Nat)

/-- The blocks of a case and the store they are read from: the `n`-th item that is stored gets the handle `n`, and the store holds its text there. -/
def build : Nat → List Item → List LungSpec.Block × List (Nat × String)
  | _, [] => ([], [])
  | n, it :: rest =>
    let (bs, m) := build (n + 1) rest
    match it with
    | .said c => (.user 0 (.ref n 0) :: bs, (n, c) :: m)
    | .reply c cs => (.assistant (.ref n 0) :: bs, (n, LungSpec.Stored.encodeAssistant c cs.toArray) :: m)
    | .answer i c => (.user 0 (.ref n 0) :: bs, (n, LungSpec.Stored.encodeToolResult i c) :: m)
    | .elidedInput h => (.elided true h :: bs, m)
    | .elidedReply h => (.elided false h :: bs, m)

/-- A context, and the store its stored blocks are read from. -/
def ctxOf (items : List Item) : List LungSpec.Block × (Nat → String) :=
  let (bs, m) := build 0 items
  (bs, fun h => ((m.find? (·.1 == h)).map (·.2)).getD "")

/-- One context of the suite: its name (printed with a difference) and the items it is built from. -/
structure Case where
  name : String
  items : List Item

def call (id name args : String := "{}") : LungSpec.Stored.Call := ⟨id, name, args⟩

/-- The context of a call nobody answered: the case the comparison has to see, and the one its own negative check uses. -/
def neverAnswered : List Item :=
  [.said "read both", .reply "" [call "c1" "read" "{\"path\":\"a\"}", call "c2" "read" "{\"path\":\"b\"}"], .answer "c1" "A"]

/-- The contexts a conversation takes: the shapes the pairing has to survive. -/
def cases : List Case :=
  [ { name := "a plain conversation: a question, an answer, a follow-up"
      items := [.said "what is the weather in Lisbon?", .reply "it is sunny, 21 degrees" [], .said "and tomorrow?"] }
  , { name := "one turn with two calls, both answered"
      items := [.said "read the two files", .reply "" [call "c1" "read" "{\"path\":\"a\"}", call "c2" "read" "{\"path\":\"b\"}"],
                .answer "c1" "A", .answer "c2" "B", .reply "both files say hi" []] }
  , { name := "a call never answered", items := neverAnswered }
  , { name := "an orphan result before its call"
      items := [.said "go", .answer "c9" "the answer to a call that is gone", .reply "" [call "c1" "read" "{}"], .answer "c1" "A"] }
  , { name := "the same call id answered twice: the newest wins"
      items := [.said "go", .reply "" [call "c1" "read", call "c2" "list"], .answer "c1" "old", .answer "c2" "L", .answer "c1" "new"] }
  , { name := "a turn with no text and two calls, answered out of order"
      items := [.said "call both", .reply "" [call "c1" "ping" "{}", call "c2" "pong" "{}"], .answer "c2" "P", .answer "c1" "Q"] }
  , { name := "an elided question and an elided reply keep the role of what they replaced"
      items := [.elidedInput 7, .reply "" [call "c1" "read" "{}"], .answer "c1" "A", .elidedReply 8] }
  , { name := "an assistant envelope with no calls is text under its role"
      items := [.said "go", .reply "" [], .elidedReply 9] }
  , { name := "a result after the next turn answers no call of the earlier one"
      items := [.reply "" [call "c1" "read" "{}"], .reply "thinking about it" [], .answer "c1" "late"] }
  ]

/-! ## The suite -/

/-- Compare the two renderings over the cases: equal output passes, each difference is printed with its one-line reason, and a rendering that proves
nothing (no message at all, or one that is not paired) fails whatever the other shows. -/
def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut ran := 0
  for c in cases do
    let (bs, st) := ctxOf c.items
    ran := ran + 1
    let s := specView st bs
    let l := libView st bs
    for d in diffText s l do
      bad := bad + 1
      IO.eprintln s!"[pairing check] FAILED: {c.name}: {d}"
    if s.isEmpty then
      bad := bad + 1
      IO.eprintln s!"[pairing check] FAILED: {c.name}: the context renders no message at all"
    if !pairedShown s then
      bad := bad + 1
      IO.eprintln s!"[pairing check] FAILED: {c.name}: the spec's messages are not paired"
    if !pairedShown l then
      bad := bad + 1
      IO.eprintln s!"[pairing check] FAILED: {c.name}: the library's messages are not paired"
  -- the comparison can fail: under another policy (no placeholder) the library shows the unanswered call differently, so a silent run above is the two
  -- agreeing, not a check that sees nothing
  let (nbs, nst) := ctxOf neverAnswered
  if (diffText (specView nst nbs) (libViewWith { policy with placeholder := "" } nst nbs)).isEmpty then
    bad := bad + 1
    IO.eprintln "[pairing check] FAILED: the comparison cannot fail: another placeholder changed nothing"
  if ran < 8 then
    bad := bad + 1
    IO.eprintln s!"[pairing check] FAILED: {ran} cases ran, fewer than the 8 this suite is written for"
  if bad == 0 then
    IO.println s!"pairing: {ran} contexts render the same in LungSpec.Stored.render and VbmLlm.OpenAI.render (roles, contents, calls, ids), and both are paired: ok"
    return 0
  else return 1

end Lung.PairingCheck
