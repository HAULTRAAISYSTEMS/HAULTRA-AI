"""A full can at the yard gets dumped before it is delivered (feat/full-at-yard-cans).

Reported from the dispatch screen 2026-11-28:

    "sometimes the container is full at the yard and need to go to the dump
     before deliverd"

Three things stood between him and dispatching that:

1. The yard strip could not SHOW the can. /api/yard-inventory selected
   status='yard' only, and a can that came back loaded is 'full_at_yard'.
   The state already existed -- it is in the containers CHECK, and the Fleet
   page paints it purple with "Full - needs dump" -- the dispatch strip just
   never read it. (loaded_at_yard is NOT added: despite the name it means on
   a truck right now, not at the yard.)

2. There was no shape for the job. Modelling it as a YARD stop with a dump
   leg -- the shape PR #154 built for yard->dump->yard -- loses the money:
   _classify_service('YARD') is None, so _build_invoice_lines_for_route
   raises no haul line and the customer is never billed the delivery. A
   Delivery with a dump leg bills both, so that is the shape.

3. A Delivery with a dump leg did not work. Legs are built primary->dump, so
   the cab sent him to the customer FIRST, carrying a full can. And the
   post-dump branch in dump_ticket reads `not _is_pr_action`, which is true
   of a Delivery -- saving the ticket marked the whole stop COMPLETED and he
   would never have delivered the can at all.

A Delivery with a dump leg is always dump-first. There is no other reading:
you cannot deliver a full can and then dump it, because the can is gone. So
it is derived, never stamped -- nothing to set wrong, and it reaches stops
that already exist.

Also widens compute_can_flow's _claimed set to PR and Swap stops. It only
scanned Deliveries, so a yard can promised to a PR stayed "swap stock" and
could be set down at the wrong customer on the way.
"""
import os, sys, tempfile, importlib
TMP = tempfile.mkdtemp()
os.environ["DATABASE_PATH"] = os.path.join(TMP, "fullyard.db")
os.environ["SECRET_KEY"] = "fullyard"
os.environ["UPLOAD_FOLDER"] = os.path.join(TMP, "up")
os.makedirs(os.environ["UPLOAD_FOLDER"], exist_ok=True)
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
app = importlib.import_module("app")

def ok(c, m):
    print(("PASS" if c else "FAIL") + " - " + m)
    if not c:
        raise SystemExit("FAILED: " + m)

_TODAY = app.now_ts()[:10]

app.init_db()
conn = app.get_db(); cur = conn.cursor(); ts = app.now_ts()
cur.execute("""INSERT INTO companies (name,slug,subscription_plan,subscription_status,max_drivers,
               yard_address,yard_city,created_at) VALUES (?,?,?,?,?,?,?,?)""",
            ("FullCo", "fullco", "pro", "active", 10, "2545 Squadron Ct", "Virginia Beach", ts))
co = cur.lastrowid
cur.execute("INSERT INTO users (username,password_hash,role,full_name,company_id,created_at) VALUES (?,?,?,?,?,?)",
            ("f_boss", "x", "boss", "Boss", co, ts)); boss = cur.lastrowid
cur.execute("INSERT INTO users (username,password_hash,role,full_name,company_id,created_at) VALUES (?,?,?,?,?,?)",
            ("f_drv", "x", "driver", "Tim", co, ts)); drv = cur.lastrowid
for _n, _a, _c in (("Dominion", "5444 Bainbridge Blvd", "Chesapeake"),
                   ("HRRC", "1613 Centerville Tpk", "Virginia Beach")):
    cur.execute("""INSERT INTO dump_locations (company_id,name,address,city,state,active,created_at)
                   VALUES (?,?,?,?,?,1,?)""", (co, _n, _a, _c, "VA", ts))
# Three cans in the yard: two empty and ready, one that came back loaded.
for _lbl, _sz, _st in (("2032", "20yd", "yard"),
                       ("3063", "30yd", "yard"),
                       ("3131", "30yd", "full_at_yard")):
    cur.execute("""INSERT INTO containers (company_id,label,size,status,created_at)
                   VALUES (?,?,?,?,?)""", (co, _lbl, _sz, _st, ts))
conn.commit(); conn.close()

app.app.config["TESTING"] = True
cl = app.app.test_client()
HJ = {"X-CSRF-Token": "tok"}
def as_boss():
    with cl.session_transaction() as s:
        s.update(user_id=boss, company_id=co, role="boss", roles=["owner", "dispatcher"], _csrf_token="tok")
def as_driver():
    with cl.session_transaction() as s:
        s.update(user_id=drv, company_id=co, role="driver", roles=["driver"], _csrf_token="tok")


# =========================================================================
# 1. the strip can see the full can
# =========================================================================
as_boss()
r = cl.get("/api/yard-inventory")
ok(r.status_code == 200, "yard inventory responds — status %s" % r.status_code)
cans = {c["label"]: c for c in r.get_json().get("cans", [])}
ok("3063" in cans, "an empty yard can is listed, as before")
ok("3131" in cans,
   "the FULL can is listed too — it could not be dispatched from the strip "
   "at all before, because the query asked for status='yard' only")
ok(cans["3131"].get("needs_dump") is True,
   "and it is flagged needs_dump, so the strip can mark it and the sheet can "
   "insist on a dump site")
ok(cans["3063"].get("needs_dump") is False,
   "an ordinary yard can is not flagged")

# loaded_at_yard means ON A TRUCK. It must never reach the yard strip.
c = app.get_db()
c.execute("UPDATE containers SET status='loaded_at_yard' WHERE company_id=? AND label='2032'", (co,))
c.commit(); c.close()
_lbls = {c["label"] for c in cl.get("/api/yard-inventory").get_json().get("cans", [])}
ok("2032" not in _lbls,
   "a loaded_at_yard can stays out — despite the name it is on a truck right "
   "now, not in the yard; adding it would offer the boss a can that is gone")


# =========================================================================
# 2. the unit: what makes a stop dump-first
# =========================================================================
ok(hasattr(app, "_is_dump_first_delivery"),
   "_is_dump_first_delivery exists — one helper, read by the legs, the cab "
   "workflow and the post-dump branch, so the three cannot drift")
_f = app._is_dump_first_delivery
ok(_f({"action": "Delivery", "dump_location": "Dominion"}) is True,
   "a Delivery WITH a dump leg is dump-first — you cannot deliver a full can "
   "and then dump it, so there is no other reading of this stop")
ok(_f({"action": "Delivery", "dump_location": ""}) is False,
   "an ordinary Delivery is not")
ok(_f({"action": "Pickup and Return", "dump_location": "Dominion"}) is False,
   "a PR dumps AFTER the customer — untouched")
ok(_f({"action": "Pull", "dump_location": "Dominion"}) is False, "so does a Pull")


# =========================================================================
# 3. the legs come out in driving order
# =========================================================================
as_boss()
r = cl.post("/api/dispatch", json={"driver_id": drv, "route_date": _TODAY, "stops": [
    {"action": "D", "address": "1613 Centerville Tpk, Virginia Beach", "customer": "Seabreeze",
     "container_size": "30yd", "dump_leg": "Dominion", "assigned_can": "3131",
     "notes": "can came back loaded — dump it on the way"},
]}, headers=HJ)
ok(r.status_code == 200, "the dump-first delivery dispatches — status %s" % r.status_code)

c = app.get_db()
rid = c.execute("SELECT id FROM routes WHERE company_id=?", (co,)).fetchone()["id"]
srow = c.execute("SELECT * FROM stops WHERE route_id=?", (rid,)).fetchone()
sid = srow["id"]
legs, _cur = app._cab_stop_legs(dict(srow), "1613 Centerville Tpk, Virginia Beach", {}, {})
_keys = [l["key"] for l in legs]
ok(_keys[0] == "dump",
   "LEG 1 is the DUMP — he is carrying a full can and empties it first; "
   "got %s" % _keys)
ok(_keys[1] == "primary",
   "LEG 2 is the customer — got %s" % _keys)
c.close()

# A normal delivery is untouched: one leg, no reordering.
as_boss()
cl.post("/api/dispatch", json={"driver_id": drv, "route_date": "2026-12-11", "stops": [
    {"action": "D", "address": "900 Plain St, Norfolk", "customer": "Plain",
     "container_size": "30yd", "assigned_can": "3063"},
]}, headers=HJ)
c = app.get_db()
rid_n = c.execute("SELECT id FROM routes WHERE company_id=? AND route_date=?",
                  (co, "2026-12-11")).fetchone()["id"]
nrow = c.execute("SELECT * FROM stops WHERE route_id=?", (rid_n,)).fetchone()
nlegs, _ = app._cab_stop_legs(dict(nrow), "900 Plain St, Norfolk", {}, {})
ok([l["key"] for l in nlegs] == ["primary"],
   "an ordinary Delivery still has exactly one leg — nothing was reordered "
   "for stops that never needed it")
c.close()


# =========================================================================
# 4. the cab walks it in the right order
# =========================================================================
as_driver()
cl.post("/driver/clock/in", data={"_csrf_token": "tok", "next": "/driver/route/%d" % rid})
cl.post("/route/%d/start" % rid, data={"_csrf_token": "tok"})
_h = cl.get("/driver/route/%d?show_stop=%d" % (rid, sid)).get_data(as_text=True)
ok('class="cab-card' in _h and "PRE-FLIGHT" not in _h, "the cab card renders")
# Assert on the form the button POSTS, not its label: a CSS comment at the top
# of every page reads "(Cab View: Arrived / Box In-Out / Go To Dump)", so a
# substring test on the label is true on every cab screen ever rendered.
ok('value="going_to_dump"' in _h,
   "the first action POSTS going_to_dump — he has a full can on the truck and "
   "the customer is the second leg")
ok('value="arrived"' not in _h,
   "and it is not Arrived at Stop — arriving at Seabreeze is not the next "
   "thing he does")

# At the dump, the ticket button appears (gated on driver_status, not action).
c = app.get_db()
c.execute("UPDATE stops SET driver_status='going_to_dump' WHERE id=?", (sid,))
c.commit(); c.close()
_h2 = cl.get("/driver/route/%d?show_stop=%d" % (rid, sid)).get_data(as_text=True)
ok("Enter Dump Ticket" in _h2, "at the dump he gets the ticket button")


# =========================================================================
# 5. saving the ticket does NOT finish the stop
# =========================================================================
# This is the landmine: dump_ticket's post-save branch reads
# `not _is_pr_action`, which is TRUE of a Delivery, so the ticket used to
# mark the whole stop completed -- and the can never reached the customer.
r = cl.post("/stop/%d/dump-ticket" % sid,
            data={"_csrf_token": "tok", "weight_tons": "2.4", "ticket_number": "T-1"},
            follow_redirects=True)
c = app.get_db()
after = c.execute("SELECT driver_status, status FROM stops WHERE id=?", (sid,)).fetchone()
c.close()
ok(after["status"] != "completed",
   "the stop is NOT completed by the dump ticket — he still has a can to "
   "deliver; this is what would have silently eaten the delivery")
ok(after["driver_status"] == "need_box_in",
   "it advances to need_box_in — the can is empty and goes to the customer; "
   "got %r" % after["driver_status"])

_h3 = cl.get("/driver/route/%d?show_stop=%d" % (rid, sid)).get_data(as_text=True)
ok("Place Empty Bin" in _h3 or "Bin In" in _h3,
   "and the cab now offers to set the bin down at Seabreeze")


# =========================================================================
# 6. billing: both lines, which is why it is a Delivery and not a YARD stop
# =========================================================================
ok(app._classify_service("Delivery") == "delivery",
   "the stop classifies as a delivery, so _build_invoice_lines_for_route "
   "raises its haul line — a YARD action classifies as None and would have "
   "billed the dump but not the delivery")


# =========================================================================
# 7. _claimed sees a can promised to a PR, not just a Delivery
# =========================================================================
as_boss()
cl.post("/api/dispatch", json={"driver_id": drv, "route_date": "2026-12-12", "stops": [
    {"action": "YARD", "address": "2545 Squadron Ct, Virginia Beach",
     "container_size": "30yd", "assigned_can": "3063", "notes": "start with it"},
    {"action": "PR", "address": "77 Middle Rd, Norfolk", "customer": "Middle",
     "container_size": "30yd", "dump_leg": "Dominion"},
    {"action": "PR", "address": "88 Later Ave, Norfolk", "customer": "Later",
     "container_size": "30yd", "dump_leg": "Dominion", "assigned_can": "3063"},
]}, headers=HJ)
c = app.get_db()
rid_c = c.execute("SELECT id FROM routes WHERE company_id=? AND route_date=?",
                  (co, "2026-12-12")).fetchone()["id"]
_mid = c.execute("SELECT * FROM stops WHERE route_id=? AND customer_name='Middle'",
                 (rid_c,)).fetchone()
ok(not app._row_get(_mid, "swap_with_prev_pull"),
   "#3063 is promised to the LATER PR, so it is not swap stock for the one "
   "in between — the can would have been set down at the wrong customer")
c.close()

# =========================================================================
# 8. the strip actually shows it, and asks for the dump site
# =========================================================================
from pathlib import Path
_P = (Path(__file__).resolve().parents[1] / "static" / "parser.html").read_text(encoding="utf-8")
ok("needs-dump" in _P and ".yard-can.needs-dump" in _P,
   "the strip has a style for a full can — it is marked, not silently mixed "
   "in with cans that are ready to go out")
ok("c.needs_dump" in _P,
   "and it reads the flag the API now returns")
ok("window.showToast" in _P,
   "showToast is exported — the yard strip is in its own <script> block and "
   "cannot see into the sheet's closure, so an unexported call does nothing "
   "at all, silently (the same reason openStopSheet is exported)")
ok("getElementById('sheet-dump')" in _P,
   "picking a full can puts the cursor on the dump site, which is the field "
   "that makes the stop dump-first")

print("ALL FULL-CAN-AT-YARD TESTS PASSED")
