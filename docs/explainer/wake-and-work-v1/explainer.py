"""Explainer deck for decision 0016, wake and work. Build: publishing build docs/explainer/wake-and-work-v1
The source of truth is docs/decisions/0016-wake-and-work.md; this deck is its plain-words version for the owner."""
from publishing.explainer import Explainer

x = Explainer(__file__, "How lung agents wake up and get work", author="lung")

x.title("Decision 0016", "How lung agents wake up and get work",
        "One door, one rule for who wakes, one waker. What we propose to build, in what order, and six questions for you.",
        "For the owner",
        notes="This deck explains one proposal: a single way for every lung agent to be woken and to receive work, "
              "and ends with the questions that need your answer. Nothing described here is built yet.")

x.statement("As built", "Five parts exist, but they are not one system",
            ["<b>A journal</b> records what an agent did, a <b>folder</b> holds what was sent to it, a <b>heartbeat</b> says if it lives.",
             "<b>One bash script</b> is the only thing that ever wakes the chief. It is not proved, and it has copied three decisions the spec already makes. It has drifted twice in two days.",
             "<b>Every message is read as if the owner wrote it.</b> That is safe only while no stranger can write.",
             "<span class='dim'>Nothing yet can take a comment from GitHub or a message from Telegram safely.</span>"],
            src="State-of-play note, 2026-11-05 (lung 5a3dfbf); scripts/chief-run; the closure gate",
            notes="Everything we need exists in pieces and is proved: the journal chain, exactly-once intake, the heartbeat. "
                  "But the wake itself is a bash script, and the folder treats every message as an owner order. "
                  "Add GitHub or Telegram before fixing that and a stranger's message becomes an order from you.")

x.statement("The idea", "Your design, with six changes we adopted",
            ["<b>Everything that wants an agent's attention</b> (a timer, GitHub, Telegram, another agent, you) knocks on <b>one door</b>. It can only add to the agent's log. It never decides.",
             "<b>A rule per role</b> says what each kind of arrival does: ignore it, keep it, or wake the agent.",
             "<b>The six changes:</b> the arrivals log is separate from the agent's own journal; who wrote it is recorded first; a timer tick is a state, not an event; keeping is not waking; authority comes from the rule, never the text; heartbeats stay out of the log.",
             "<span class='dim'>A fresh process per wake, so an idle agent costs nothing.</span>"],
            src="docs/decisions/0016-wake-and-work.md, section 2",
            notes="Your shape stands: producers only append, a policy per role, a fresh process per wake. "
                  "The six changes are about what the log is, who is trusted to write it, and keeping idle free.")

x.diagram("The picture", "Everything goes through one door", "diagram.svg",
          src="Diagram: drawn for this deck; decision 0016, section 3",
          notes="Read left to right. Producers ask the door to add something. The door says who wrote it, refuses what it may not accept, "
                "and writes it to that agent's spool before it answers. The waker applies the role's rule and is the only thing that starts an agent. "
                "The agent reads what arrived, then ends.")

x.cards("Two kinds of arrival", "A fact is kept. A state is only remembered once.",
        [("Event", "Something happened once and has text: your steer, a GitHub comment, a Telegram message, a child agent's report. "
                   "It is kept, in order, never merged. A repeat of the same one is ignored.", "accent"),
         ("Level", "A condition that stays true: <i>it is time</i>, <i>the charter changed</i>, <i>a worker is dead</i>. "
                   "It has no text and leaves no line. The door flips one switch, flipping it again changes nothing.", "detour"),
         ("Why it matters", "A timer that wrote a line every 15 minutes would fill the log with 96 empty lines a day per agent. "
                            "As a level, an idle day writes nothing and costs nothing.", "hit")],
        lesson=("Rule", "Events are bounded by a cap, levels by their fixed list of names; neither can grow without limit."),
        src="decision 0016, D3 and section 4",
        notes="This is the change that keeps the best property of the current tick: an idle tick costs zero. Facts are kept; conditions are a switch.")

x.contrast("A worked example", "A stranger says: delete the repo",
           ("If we only added GitHub", "With the door"),
           "The text lands in the same folder as your orders. It is read as sent by the owner, and a file whose name starts with “stop-” is a stop.",
           "The door stamps it: signer GitHub, channel observer, kind hook, taken from who called, never from the text.",
           [("Does it wake the steward?", "No. The rule for observer text is: keep, do not wake."),
            ("Does the steward see it?", "As a headline. It reads the text only if it asks, and then as data with a label."),
            ("Can it stop anything?", "No. A stop only counts from you or the agent's commissioner."),
            ("What if GitHub sends it three times?", "One line, one effect.")],
           src="decision 0016, scenarios 3, 4, 12; section 8",
           notes="Walk the four questions. The point is that authority comes from who knocked, which the door records, and the rule table, never from the words.")

x.cards("Keeping is not waking", "Three answers, set by the role's rule",
        [("Ignore", "Not even stored. Noise a role never wants.", "muted"),
         ("Keep", "Written down, in order, safe. The agent sees it the next time it runs. Nothing starts.", "accent"),
         ("Wake", "Start a fresh run now, if the budget allows. A wake is a request to run, never an order.", "hit")],
        lesson=("Also", "For a tick, the answer is <i>check</i>: wake only if the role's standing questions say there is work. That is the old pre-check, now written once, proved, and tested against the old one."),
        src="decision 0016, D4 and section 7",
        notes="Recording and waking are separate. The off switch turns every wake into keep: producers keep adding, nothing starts, and nothing is missed when you lift it.")

x.cards("Guards", "What stops a bad day from costing money or silence",
        [("Idle is free", "No work, no model call, no line written. Only a status line is rewritten so the watcher knows the timer lives.", "hit"),
         ("Wake budget", "At most N starts per window, a printed limit. Over it the answer is <i>throttled</i>, said out loud, and nothing is lost.", "accent"),
         ("Dead is loud", "A dead, stalled or unknown agent is never restarted by a tick. It refuses and tells you, as it does now.", "red"),
         ("Off switch", "One file. Producers still add; nothing wakes; lift it and the backlog is delivered.", "detour"),
         ("Full is refused", "Too many unread: the door says no, the producer keeps its place, and a single <i>overflow</i> flag is raised.", "approx"),
         ("Watched from outside", "A second machine checks the waker's status line and the heartbeats, and alerts you inside two ticks.", "muted")],
        src="decision 0016, sections 7, 10, 11",
        notes="These are the guards. Each is a theorem to prove or a test to pass. The watcher lives on a different host so it can notice the whole host dying.")

x.statement("What we will prove", "Short lists of promises, to be proved",
            ["<b>The door:</b> it only adds; the same id twice is one line; it refuses what a caller may not send; who wrote it never comes from the text; it never exceeds its cap; an answer of yes means it is on disk.",
             "<b>The waker:</b> it starts an agent exactly when the rule and the budget say so; an idle check writes nothing; off never starts one; a dead agent is never started; a second run never starts beside a live one.",
             "<b>After a crash:</b> nothing is lost and nothing is done twice.",
             "<span class='dim'>These are Lean theorems built on ones already proved (exactly-once intake, one writer, the heartbeat, the bounded queue).</span>"],
            src="decision 0016, section 9",
            notes="You do not need the names. The point is that the promises are stated as theorems, not as test hopes, and reuse existing proofs.")

x.cards("The order", "Three milestones, smallest first",
        [("1. The door and the timer", "About 14 slices. Who-wrote-it first, then the chief's wake decision moved into Lean and tested against the old script, then the door, then chef's timer through it. The old script goes last.", "accent"),
         ("2. The steward and GitHub", "About 8 slices. A watcher for one repo's issues, labels, pull requests, comments, reviews and pushes. Message text kept beside the log by hash so it can expire. The chained log slides in.", "detour"),
         ("3. Telegram and agents", "About 6 slices. Agents message each other through the door; a Telegram client that only calls out (no listener); replies go back to whoever wrote.", "hit")],
        lesson=("Each slice", "closes a loop end to end, ships off by default, and lands spec first. Slices that touch the protected files wait for a separate review of what could go wrong."),
        src="decision 0016, section 14; the earlier estimate was 38-59 slices for the whole refactor",
        notes="Roughly 28 slices planned across two lanes, plus deferred items: a webhook listener, long-lived agents, supervisor wiring.")

x.cards("Questions 1 to 4", "What we need from you (recommendation first)",
        [("1. Door first, chained log second?", "<b>Recommend yes.</b> Build the door on the current folder; slide the tamper-evident log in behind it in milestone 2. <i>Changes:</i> when the chain arrives, nothing else.", "accent"),
         ("2. Turn chef's timer on?", "<b>Recommend yes, after one shadow day</b> of the old and new side by side with no difference. <i>Changes:</i> chef starts waking the chief by itself, under the current caps.", "detour"),
         ("3. Wake budgets?", "<b>Recommend</b> chief 6 an hour, 10 minutes apart; steward 12 an hour, 2 minutes apart. <i>Changes:</i> the most a bad source can cost.", "hit"),
         ("4. How long to keep message text?", "<b>Recommend</b> 30 days for strangers, 180 for you and agents; the log keeps fingerprints forever. <i>Changes:</i> disk and privacy; nothing breaks when text expires.", "approx")],
        cols=2, top=290,
        src="decision 0016, section 16",
        notes="Take them in order. Each has a default so a quiet yes is enough.")

x.cards("Questions 5 to 8", "What we need from you (recommendation first)",
        [("5. GitHub by polling or by webhook?", "<b>Recommend polling first.</b> About a minute of delay, no open port, no new C code. A webhook listener only if a minute is too slow.", "accent"),
         ("6. Who counts as you?", "<b>Recommend</b> one Telegram user id and one GitHub login; everyone else is a stranger: kept, never obeyed. <i>Changes:</i> we need the two ids.", "detour"),
         ("7. Strangers' text pulled, never pushed?", "<b>Recommend yes.</b> An agent sees a headline and reads the text only on request, as labelled data. <i>Changes:</i> a steward will not react to a stranger by itself; you can still steer it.", "hit"),
         ("8. Which two machines watch each other?", "<b>Recommend chef and x.</b> <i>Changes:</i> where the watcher units live (fleet-ops).", "approx")],
        cols=2, top=290,
        src="decision 0016, section 16",
        notes="Questions 6 and 7 are the ones that decide how much a stranger can influence the agents.")

x.closing("To remember", "One door, one rule, one waker", "Idle costs nothing, strangers are data, and nothing is lost or done twice.",
          [("1", "Who wrote it is recorded first, by the door, never read from the text."),
           ("2", "Keeping an arrival and waking an agent are two different decisions."),
           ("3", "The old bash script becomes just one more producer, then goes away.")],
        src="docs/decisions/0016-wake-and-work.md",
        notes="Close on the three points and ask for the eight answers; a quiet yes to every recommendation lets milestone 1 start.")

TITLE, S, NOTES, AUTHOR = x.TITLE, x.S, x.NOTES, x.AUTHOR
