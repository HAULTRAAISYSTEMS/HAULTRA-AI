"""The driver can correct a stop from the cab (feat/driver-stop-fix).

Asked for 2026-11-28:

    "i need the driver to have more room to edit routes . if an route , can
     number , address or anything that needs to be corrected or fixed"
    "yes the driver should be able to change P D PR all of the above . only
     because i dont want the boss to have to go and correct every single
     thing on the app when something gets canceled or changed durning the day"

Before this, /stop/<id>/edit was @boss_required and the driver's only write
paths were reorder, add-stop and the exception reports. He could add a stop
he invented but not fix a digit in the one in front of him.

Two guardrails, and one hazard that would have stranded him.

COMPLETED STOPS stay the boss's. The action code is what
_build_invoice_lines_for_route bills from -- _classify_service turns it into
the haul line -- so changing it on a finished stop is editing an invoice
after the fact. Everything pending or in progress he can change freely,
which is the case he actually described.

THE HAZARD: each action has its own workflow map, and driver_status moves
through it. A driver sitting at need_box_in on a PR who switches it to a
Pull lands in a map with no need_box_in step: the button disappears and
there is no way forward on a stop he is standing at. So an action change
clamps driver_status back to a state every flow has. Without that, giving
him the action chip would have been worse than not giving it to him.
"""
import os, sys, tempfile, importlib
TMP = tempfile.mkdtemp()
os.environ["DATABASE_PATH"] = os.path.join(TMP, "dfix.db")
os.environ["SECRET_KEY"] = "dfix"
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
            ("FixCo", "fixco", "pro", "active", 10, "2545 Squadron Ct", "Virginia Beach", ts))
co = cur.lastrowid
cur.execute("INSERT INTO users (username,password_hash,role,full_name,company_id,created_at) VALUES (?,?,?,?,?,?)",
            ("x_boss", "x", "boss", "Boss", co, ts)); boss = cur.lastrowid
cur.execute("INSERT INTO users (username,password_hash,role,full_name,company_id,created_at) VALUES (?,?,?,?,?,?)",
            ("x_drv", "x", "driver", "Tim", co, ts)); drv = cur.lastrowid
cur.execute("INSERT INTO users (username,password_hash,role,full_name,company_id,created_at) VALUES (?,?,?,?,?,?)",
            ("x_other", "x", "driver", "Other", co, ts)); other = cur.lastrowid
cur.execute("""INSERT INTO dump_locations (company_id,name,address,city,state,active,created_at)
               VALUES (?,?,?,?,?,1,?)""", (co, "Dominion", "5444 Bainbridge Blvd", "Chesapeake", "VA", ts))
conn.commit(); conn.close()

app.app.config["TESTING"] = True
cl = app.app.test_client()
HJ = {"X-CSRF-Token": "tok"}
def as_boss():
    with cl.session_transaction() as s:
        s.update(user_id=boss, company_id=co, role="boss", roles=["owner", "dispatcher"], _csrf_token="tok")
def as_driver(uid=None):
    with cl.session_transaction() as s:
        s.update(user_id=uid or drv, company_id=co, role="driver", roles=["driver"], _csrf_token="tok")

as_boss()
r = cl.post("/api/dispatch", json={"driver_id": drv, "route_date": _TODAY, "stops": [
    {"action": "PR", "address": "123 Wrong St, Norfolk", "customer": "Seabrese",
     "container_size": "20yd", "dump_leg": "Dominion"},
    {"action": "D", "address": "456 Second Ave, Norfolk", "customer": "Second",
     "container_size": "30yd"},
]}, headers=HJ)
ok(r.status_code == 200, "the day dispatches — status %s" % r.status_code)
c = app.get_db()
rid = c.execute("SELECT id FROM routes WHERE company_id=?", (co,)).fetchone()["id"]
s1 = c.execute("SELECT id FROM stops WHERE route_id=? AND customer_name='Seabrese'", (rid,)).fetchone()["id"]
s2 = c.execute("SELECT id FROM stops WHERE route_id=? AND customer_name='Second'", (rid,)).fetchone()["id"]
c.close()

as_driver()
cl.post("/driver/clock/in", data={"_csrf_token": "tok", "next": "/driver/route/%d" % rid})
cl.post("/route/%d/start" % rid, data={"_csrf_token": "tok"})

URL = "/api/stops/%d/driver-fix"


# =========================================================================
# 1. the plain correction
# =========================================================================
r = cl.post(URL % s1, json={"customer_name": "Seabreeze", "address": "1613 Centerville Tpk",
                            "assigned_can": "3131", "container_size": "30yd"}, headers=HJ)
ok(r.status_code == 200, "the driver may fix his own stop — status %s" % r.status_code)
c = app.get_db()
row = c.execute("SELECT * FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(row["customer_name"] == "Seabreeze", "the misspelled customer is corrected")
ok(row["address"] == "1613 Centerville Tpk", "and the wrong address")
ok((app._row_get(row, "assigned_can") or "") == "3131",
   "and the can number — the thing he most often has to fix, because the "
   "boss dispatches from memory and the number on the can is the truth")
ok(row["container_size"] == "30yd", "and the size")

# Untouched fields stay untouched: a partial POST is a correction, not a wipe.
ok((row["dump_location"] or "") == "Dominion",
   "a field he did not send is left alone — sending three fields does not "
   "blank the rest of the stop")


# =========================================================================
# 2. the boss finds out
# =========================================================================
c = app.get_db()
_al = c.execute("SELECT * FROM alerts WHERE company_id=? AND entity_id=? ORDER BY id DESC",
                (co, s1)).fetchone()
c.close()
ok(_al is not None, "an alert is raised — the edit is on the record, not silent")
ok(app._row_get(_al, "actor_user_id") == drv, "and it names who made it")
_body = (app._row_get(_al, "body") or "") + (app._row_get(_al, "title") or "")
ok("Seabreeze" in _body or "address" in _body.lower(),
   "and says what changed, so the boss can disagree with it")


# =========================================================================
# 3. the action code — what he explicitly asked for
# =========================================================================
r = cl.post(URL % s1, json={"action": "P"}, headers=HJ)
ok(r.status_code == 200, "he can change PR to P — status %s" % r.status_code)
c = app.get_db()
row = c.execute("SELECT * FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok("pull" in (row["action"] or "").lower(),
   "the stop is a Pull now; got %r" % row["action"])


# =========================================================================
# 4. the hazard: an action change never strands him mid-stop
# =========================================================================
c = app.get_db()
c.execute("UPDATE stops SET action='Pickup and Return', driver_status='need_box_in', "
          "arrived_at=? WHERE id=?", (app.now_ts(), s1))
c.commit(); c.close()
r = cl.post(URL % s1, json={"action": "P"}, headers=HJ)
ok(r.status_code == 200, "switching action mid-stop is accepted")
c = app.get_db()
row = c.execute("SELECT * FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(row["driver_status"] in ("pending", "arrived"),
   "driver_status is clamped to a step every workflow has — a Pull's map "
   "has no need_box_in, so leaving it there would have hidden every button "
   "on a stop he is standing at; got %r" % row["driver_status"])
ok(row["driver_status"] == "arrived",
   "and since he HAD arrived, it clamps to arrived rather than throwing "
   "away the fact that he is standing there")

# A no-action edit leaves his place in the flow alone.
c = app.get_db()
c.execute("UPDATE stops SET driver_status='going_to_dump' WHERE id=?", (s1,))
c.commit(); c.close()
cl.post(URL % s1, json={"customer_name": "Seabreeze Pools"}, headers=HJ)
c = app.get_db()
row = c.execute("SELECT driver_status FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(row["driver_status"] == "going_to_dump",
   "fixing a name does NOT move him in the workflow — only an action change "
   "re-decides the steps")


# =========================================================================
# 5. completed stops are the boss's
# =========================================================================
c = app.get_db()
c.execute("UPDATE stops SET status='completed', driver_status='completed', completed_at=? WHERE id=?",
          (app.now_ts(), s2))
c.commit(); c.close()
r = cl.post(URL % s2, json={"action": "P"}, headers=HJ)
ok(r.status_code == 400,
   "a finished stop is refused — its action is what the invoice bills from, "
   "so changing it after the fact is editing a bill; got %s" % r.status_code)
c = app.get_db()
row = c.execute("SELECT action FROM stops WHERE id=?", (s2,)).fetchone()
c.close()
ok("deliver" in (row["action"] or "").lower(), "and it really did not change")
ok("boss" in (r.get_json().get("error") or "").lower(),
   "and the message tells him who can fix it, instead of just saying no")


# =========================================================================
# 6. another driver's stop is not his to edit
# =========================================================================
as_driver(other)
r = cl.post(URL % s1, json={"customer_name": "Hijack"}, headers=HJ)
ok(r.status_code == 404,
   "a driver cannot edit a stop on someone else's route; got %s" % r.status_code)
c = app.get_db()
row = c.execute("SELECT customer_name FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(row["customer_name"] != "Hijack", "and nothing was written")

as_boss()
r = cl.post(URL % s1, json={"customer_name": "BossTry"}, headers=HJ)
# @driver_required bounces a non-driver with a redirect, which is what every
# other driver endpoint here does. The point is that he does not get through,
# not which refusal code he gets -- the boss has his own editor, with the
# fields this one deliberately withholds.
ok(r.status_code != 200,
   "the endpoint is the DRIVER's door; got %s" % r.status_code)
c = app.get_db()
row = c.execute("SELECT customer_name FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(row["customer_name"] != "BossTry", "and nothing was written by that route")


# =========================================================================
# 7. the fields this endpoint will not take
# =========================================================================
as_driver()
c = app.get_db()
_before = c.execute("SELECT * FROM stops WHERE id=?", (s1,)).fetchone()
_price_before = app._row_get(_before, "price_cents")
c.close()
r = cl.post(URL % s1, json={"price_cents": 999999, "dump_location": "Somewhere Else",
                            "route_id": 4242, "customer_name": "Seabreeze Pools"},
            headers=HJ)
ok(r.status_code == 200, "the request is accepted for its legitimate field")
c = app.get_db()
row = c.execute("SELECT * FROM stops WHERE id=?", (s1,)).fetchone()
c.close()
ok(app._row_get(row, "price_cents") == _price_before,
   "price is ignored — a driver correcting an address must not be able to "
   "reprice the job from the cab")
ok((row["dump_location"] or "") == "Dominion",
   "and so is the dump site: where the load goes is a dispatch decision with "
   "a disposal rate attached to it")
ok(row["route_id"] == rid, "and the stop cannot be moved to another route")


# =========================================================================
# 8. the cab offers it
# =========================================================================
_h = cl.get("/driver/route/%d?show_stop=%d" % (rid, s1)).get_data(as_text=True)
ok('class="cab-card' in _h and "PRE-FLIGHT" not in _h, "the cab card renders")
ok("cabFixStop(" in _h,
   "the ... menu has an Edit item wired to a handler — asserting on the "
   "onclick target, not a label, because label text recurs in CSS comments "
   "and help copy all over this page")

ok("window.cabFixStop = function" in _h,
   "and the handler is actually defined on the page — an onclick naming a "
   "function that is not in scope is a dead button, which is how the "
   "couldn't-dump item broke before")
ok("window.__cabFix" in _h and '"customer_name"' in _h,
   "the sheet is prefilled from values the SERVER hands over, not scraped "
   "from the card — the card shows the ACTIVE LEG's address, so on a "
   "dump-first delivery scraping would rewrite the customer's address to "
   "the landfill's the first time he fixed a typo")
ok(".cabfix-chip" in _h and "min-height:52px" in _h,
   "the sheet ships its own styles with 52px targets — this gets used at "
   "the kerb with one hand")

# A finished stop carries none of it: no menu item, no prefill, nothing to tap.
_h2 = cl.get("/driver/route/%d?show_stop=%d" % (rid, s2)).get_data(as_text=True)
ok("cabFixStop(%d)" % s2 not in _h2,
   "a completed stop offers no Fix item — the endpoint would refuse it, and "
   "a button that always errors is worse than no button")

print("ALL DRIVER-STOP-FIX TESTS PASSED")
