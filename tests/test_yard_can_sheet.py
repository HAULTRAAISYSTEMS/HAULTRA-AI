"""A yard can survives changing the action (fix/yard-can-sheet).

Reported from the dispatch screen 2026-11-28, tapping a can in the yard strip:

    "when i click an container it pulls up as an D and wont let me switch to
     anything else"

The action chips were never disabled -- he could click them. What he could not
do was keep the can. Two separate places tested for the action:

    renderSheetCanField:  needsCan = (sheetAction === 'D' || ... === 'YARD')
    commitSheet:          sheetAssignedCan = ((sheetAction === 'D' || ...

so tapping PR hid the YARD CAN row and committed an empty can. From the chair
that is indistinguishable from a locked control: the thing you were dispatching
vanishes, so switching is pointless.

The 2026-11-14 comment on the second one literally said "must match
renderSheetCanField above, or the picker shows a can and saving silently drops
it." It then drifted anyway, because matching by hand is not a mechanism. So
the real fix is ONE list, CAN_ACTIONS, read by both -- and this file guards the
mechanism, not the symptom. A future hand-written action test in either
function fails here.

Three more defects of the same family, all silent, all in the same sheet:

  * edit mode never copied assigned_can back, so changing the can on an
    existing stop toasted "Stop updated" and kept the old number;
  * the can <select> had no change listener, so sheetAssignedCan only ever
    held the chip's can -- hand-pick #3063, change the action, and the
    rebuild restored #3131 under you;
  * the chip's tooltip still said "Tap to use on a Delivery".

These are source-level assertions, in the shape of test_safe_area_insets.py:
there is no JS runner here, and the logic being guarded is a constant and two
call sites, which read reliably from source.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = (ROOT / "static" / "parser.html").read_text(encoding="utf-8")


def ok(c, m):
    print(("PASS" if c else "FAIL") + " - " + m)
    if not c:
        raise SystemExit("FAILED: " + m)


def body_of(fn_name):
    """Source of one top-level `function name(...) { ... }`, brace-matched."""
    m = re.search(r"function\s+" + re.escape(fn_name) + r"\s*\([^)]*\)\s*\{", SRC)
    if not m:
        return ""
    i = m.end() - 1
    depth = 0
    for j in range(i, len(SRC)):
        if SRC[j] == "{":
            depth += 1
        elif SRC[j] == "}":
            depth -= 1
            if depth == 0:
                return SRC[m.start():j + 1]
    return ""


# ── 1. one list, and it holds the four actions that carry a can out ────────
m = re.search(r"var\s+CAN_ACTIONS\s*=\s*\[([^\]]*)\]", SRC)
ok(m is not None, "CAN_ACTIONS exists — the single source of truth for which "
                  "actions can carry a yard can out on the truck")
codes = {c.strip().strip("'\"") for c in m.group(1).split(",") if c.strip()}
ok(codes == {"D", "YARD", "PR", "S"},
   "it is exactly D, YARD, PR, S — PR and S are the ones he was missing; "
   "got %s" % sorted(codes))

ok(re.search(r"function\s+actionNeedsCan\s*\(", SRC) is not None,
   "actionNeedsCan() is the only way to ask the question")


# ── 2. both call sites ask through it, neither re-lists the actions ────────
can_field = body_of("renderSheetCanField")
commit = body_of("commitSheet")
ok(can_field and commit, "both functions were found in source")

ok("actionNeedsCan(sheetAction)" in can_field,
   "renderSheetCanField decides the YARD CAN row through actionNeedsCan — so "
   "switching to PR keeps the row on screen")
ok("actionNeedsCan(sheetAction)" in commit,
   "commitSheet captures the can through the SAME call — the field you can "
   "see and the value that gets saved can no longer disagree")

# The drift guard. This is the assertion that would have caught the original.
_HAND_WRITTEN = re.compile(r"sheetAction\s*===\s*['\"](?:D|YARD|PR|S)['\"]")
for _name, _body in (("renderSheetCanField", can_field), ("commitSheet", commit)):
    ok(not _HAND_WRITTEN.search(_body),
       "%s does not hand-write an action comparison — that is exactly how the "
       "two sides drifted apart last time, under a comment warning about it"
       % _name)


# ── 3. edit mode saves the can ─────────────────────────────────────────────
ok(re.search(r"existing\.assigned_can\s*=\s*fields\.assigned_can", commit) is not None,
   "edit mode copies assigned_can back — changing the can on an existing stop "
   "no longer toasts success and keeps the old number")

# Every other field it copies was already there; assert the set so a future
# field added to `fields` and forgotten here shows up as a failure to think.
_copied = set(re.findall(r"existing\.(\w+)\s*=\s*fields\.", commit))
ok({"action", "address", "customer", "container_size",
    "dump_leg", "return_leg", "notes", "assigned_can"} <= _copied,
   "and it still copies everything it copied before — got %s" % sorted(_copied))


# ── 4. a hand-picked can is remembered across a rebuild ────────────────────
ok("__canBound" in can_field and "addEventListener('change'" in can_field,
   "the can <select> writes its value back to sheetAssignedCan on change, so "
   "picking #3063 and then changing the action does not restore #3131")
ok(can_field.count("sel.__canBound") >= 2,
   "the listener is bound once, not on every rebuild — the select is "
   "re-rendered on each action and size change")


# ── 5. the strip no longer calls itself a Delivery shortcut ────────────────
ok("Tap to use on a Delivery" not in SRC,
   "the yard chip's tooltip no longer tells him it is only for Deliveries")
ok("Tap to put this can on a stop" in SRC, "it says what it actually does now")

# D stays the DEFAULT the chip opens with — common case, and the point of the
# fix is that it is now changeable, not that it is gone.
ok(re.search(r"openStopSheet\(\{\s*action:\s*'D'", SRC) is not None,
   "the chip still opens on D as a default — the fix is that switching away "
   "from it now keeps the can, not that the default changed")

print("ALL YARD-CAN-SHEET TESTS PASSED")
