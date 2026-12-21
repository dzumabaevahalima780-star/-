import csv
import datetime
import hashlib
import html
import io
import hmac
import json
import os
import re
import secrets
import sqlite3
import sys
import tempfile
import time
import zipfile
from collections import defaultdict, deque

from flask import Flask, Response, abort, g, jsonify, request, send_file, send_from_directory, session
from werkzeug.security import check_password_hash, generate_password_hash

BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, "data")
UPLOADS = os.path.join(DATA, "uploads")
STATIC = BASE  # index.html жана logo.jpg server.py менен бир папкада
DB_PATH = os.path.join(DATA, "kafedra.db")
os.makedirs(UPLOADS, exist_ok=True)


def _persisted(name, make):
    """Сырды (secret) файлда сактайт, ошондо сервер өчүп-күйгөндө сессиялар жоголбойт."""
    path = os.path.join(DATA, name)
    if os.path.exists(path):
        return open(path, encoding="utf-8").read().strip()
    value = make()
    with open(path, "w", encoding="utf-8") as f:
        f.write(value)
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass
    return value


SECRET_KEY = os.environ.get("SECRET_KEY") or _persisted("secret.key", lambda: secrets.token_hex(32))
STAFF_CODE = os.environ.get("STAFF_CODE") or _persisted("staff_code.txt", lambda: secrets.token_urlsafe(8))

PRIVATE = os.environ.get("PRIVATE", "0") == "1"

app = Flask(__name__, static_folder=None)
app.config.update(
    SECRET_KEY=SECRET_KEY,
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=os.environ.get("HTTPS", "0") == "1",  # HTTPS болгондо HTTPS=1 коюңуз
    MAX_CONTENT_LENGTH=16 * 1024 * 1024,
)

# ---------- Константалар (сайттын JS кодундагы менен бирдей) ----------
TYPES = {"achievement", "research", "umk", "edu", "video", "doc", "link", "practice"}
ALLOW = {
    "student": {"achievement", "research", "practice", "doc", "link"},
    "teacher": {"research", "achievement", "umk", "edu", "video", "doc", "link", "practice"},
}
RANKS = {"teacher", "methodist", "head"}
LEVELS = {"bachelor": {"1", "2", "3", "4", "5"}, "master": {"1", "2"}}
FORMS = {"day", "ext"}
DIRS = {"phys", "inf", "physinf", "ict"}
SECTIONS = {"found", "heads", "changes", "ach"}
COLLECTIONS = {"accounts", "posts", "history", "grads", "reports"}
YEAR_RE = re.compile(r"^\d{4}-\d{4}$")
ALLOWED_EXT = {
    "pdf", "doc", "docx", "xls", "xlsx", "ppt", "pptx", "txt", "csv", "md", "json", "zip",
    "png", "jpg", "jpeg", "gif", "webp", "mp4", "webm",
}
INLINE_EXT = {"pdf", "png", "jpg", "jpeg", "gif", "webp", "mp4", "webm", "txt"}
ID_RE = re.compile(r"^[A-Za-z0-9_\-]{1,40}$")
FILE_URL_RE = re.compile(r"^/uploads/[A-Za-z0-9_.\-]+$")


# ---------- База ----------
def db():
    if "db" not in g:
        g.db = sqlite3.connect(DB_PATH)
        g.db.row_factory = sqlite3.Row
    return g.db


@app.teardown_appcontext
def close_db(_exc):
    conn = g.pop("db", None)
    if conn is not None:
        conn.close()


def init_db():
    conn = sqlite3.connect(DB_PATH)
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS docs(col TEXT NOT NULL, id TEXT NOT NULL, data TEXT NOT NULL,
                                        PRIMARY KEY(col, id));
        CREATE TABLE IF NOT EXISTS creds(id TEXT PRIMARY KEY, hash TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS invites(code TEXT PRIMARY KEY, role TEXT NOT NULL, note TEXT DEFAULT '',
                                           max_uses INTEGER NOT NULL, uses INTEGER NOT NULL DEFAULT 0,
                                           created_by TEXT, created_at INTEGER, expires_at INTEGER,
                                           revoked INTEGER NOT NULL DEFAULT 0, used_by TEXT NOT NULL DEFAULT '[]');
        """
    )
    conn.commit()
    conn.close()


def get_doc(col, doc_id):
    row = db().execute("SELECT data FROM docs WHERE col=? AND id=?", (col, doc_id)).fetchone()
    return json.loads(row["data"]) if row else None


def put_doc(col, doc_id, data):
    data = dict(data)
    data["id"] = doc_id
    db().execute(
        "INSERT INTO docs(col,id,data) VALUES(?,?,?) "
        "ON CONFLICT(col,id) DO UPDATE SET data=excluded.data",
        (col, doc_id, json.dumps(data, ensure_ascii=False)),
    )
    db().commit()
    return data


def del_doc(col, doc_id):
    db().execute("DELETE FROM docs WHERE col=? AND id=?", (col, doc_id))
    db().commit()


def all_docs(col):
    rows = db().execute("SELECT data FROM docs WHERE col=?", (col,)).fetchall()
    return [json.loads(r["data"]) for r in rows]


# ---------- Жардамчылар ----------
def fail(msg, code=400):
    return jsonify({"error": msg}), code


def current_user():
    uid = session.get("uid")
    return get_doc("accounts", uid) if uid else None


def is_staff(acc):
    return bool(acc and acc.get("role") == "teacher" and acc.get("rank") in ("methodist", "head"))


def clean(value, limit):
    return str(value or "").strip()[:limit]


def name_key(name):
    return re.sub(r"\s+", " ", name.strip()).lower()


def account_id(name):
    return hashlib.sha256(name_key(name).encode("utf-8")).hexdigest()[:24]


def student_fields(src):
    level = src.get("level") if src.get("level") in LEVELS else "bachelor"
    course = str(src.get("course") or "")
    if course not in LEVELS[level]:
        course = "1"
    return {
        "level": level,
        "form": src.get("form") if src.get("form") in FORMS else "day",
        "course": course,
        "group": clean(src.get("group"), 20),
        "direction": src.get("direction") if src.get("direction") in DIRS else "physinf",
    }


def teacher_fields(src):
    return {"position": clean(src.get("position"), 100), "degree": clean(src.get("degree"), 100)}


# ---------- Окуу жылы (1-сентябрдан башталат) ----------
def academic_year(ts_ms=None):
    d = datetime.datetime.fromtimestamp((ts_ms or time.time() * 1000) / 1000)
    return "%d-%d" % ((d.year, d.year + 1) if d.month >= 9 else (d.year - 1, d.year))


def next_year(y):
    a = int(y.split("-")[0])
    return "%d-%d" % (a + 1, a + 2)


def current_year():
    """Акыркы жабылган отчеттон кийинки жыл; отчет жок болсо — календардык окуу жылы."""
    years = sorted(r["year"] for r in all_docs("reports"))
    return next_year(years[-1]) if years else academic_year()


def to_int(v, lo=0, hi=10**9):
    try:
        return max(lo, min(hi, int(v)))
    except (TypeError, ValueError):
        return lo


def clean_report(src, year):
    def entries(key, role):
        out = []
        for e in (src.get(key) or [])[:3000]:
            if not isinstance(e, dict) or not ID_RE.match(str(e.get("id", ""))):
                continue
            out.append({
                "id": e["id"], "role": role, "name": clean(e.get("name"), 80),
                "rank": e.get("rank") if e.get("rank") in RANKS else "",
                "position": clean(e.get("position"), 100), "degree": clean(e.get("degree"), 100),
                "level": e.get("level") if e.get("level") in LEVELS else "",
                "form": e.get("form") if e.get("form") in FORMS else "",
                "course": clean(e.get("course"), 2), "group": clean(e.get("group"), 20),
                "direction": e.get("direction") if e.get("direction") in DIRS else "",
                "score": to_int(e.get("score")), "works": to_int(e.get("works")), "place": to_int(e.get("place"), 1),
            })
        return out

    totals = src.get("totals") or {}
    by = {k: to_int(v) for k, v in (totals.get("byType") or {}).items() if k in TYPES}
    return {
        "year": year, "closedAt": int(time.time() * 1000),
        "nT": to_int(src.get("nT")), "nS": to_int(src.get("nS")),
        "teachers": entries("teachers", "teacher"), "students": entries("students", "student"),
        "totals": {"teachers": to_int(totals.get("teachers")), "students": to_int(totals.get("students")),
                   "posts": to_int(totals.get("posts")), "byType": by},
    }


# ---------- Кирүү коддору (методист берет) ----------
CODE_ALPHABET = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"  # окшош белгилер (0/O, 1/I) жок


def norm_code(raw):
    return re.sub(r"[^A-Za-z0-9]", "", str(raw or "")).upper()


def show_code(code):
    return code[:4] + "-" + code[4:]


def invite_view(r):
    used = []
    for uid in json.loads(r["used_by"] or "[]"):
        a = get_doc("accounts", uid)
        used.append(a["name"] if a else "—")
    creator = get_doc("accounts", r["created_by"]) if r["created_by"] else None
    now = int(time.time() * 1000)
    status = "revoked" if r["revoked"] else "expired" if r["expires_at"] and r["expires_at"] < now \
        else "full" if r["uses"] >= r["max_uses"] else "active"
    return {"code": show_code(r["code"]), "role": r["role"], "note": r["note"], "maxUses": r["max_uses"],
            "uses": r["uses"], "createdAt": r["created_at"], "expiresAt": r["expires_at"], "status": status,
            "createdBy": creator["name"] if creator else "", "usedBy": used}


# Жөнөкөй чектөө: бир IP үчүн мүнөтүнө 10 кирүү/катталуу аракети
_attempts = defaultdict(deque)


def throttled():
    now = time.time()
    q = _attempts[request.remote_addr or "?"]
    while q and now - q[0] > 60:
        q.popleft()
    if len(q) >= 10:
        return True
    q.append(now)
    return False


@app.after_request
def headers(resp):
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "SAMEORIGIN"
    resp.headers["Referrer-Policy"] = "same-origin"
    return resp


# ---------- Баракчалар ----------
SITE_NAME = "Физика жана информатика кафедрасы"
TITLES = {
    "": SITE_NAME,
    "history": "Кафедранын тарыхы · " + SITE_NAME,
    "staff": "Профессордук-окутуучулук курам · " + SITE_NAME,
    "students": "Студенттер · " + SITE_NAME,
    "ads": "Жарнама · " + SITE_NAME,
    "practice": "Практика · " + SITE_NAME,
    "rating": "Рейтинг · " + SITE_NAME,
}
PRIVATE_SLUGS = {"login", "cabinet", "users", "invites"}
PROFILE_RE = re.compile(r"^p-[A-Za-z0-9_\-]{1,40}$")


def site_url():
    """Сайттын так дареги. Домен коюлгандан кийин SITE_URL=https://домен.kg деп көрсөтүңүз."""
    return (os.environ.get("SITE_URL") or request.host_url).rstrip("/")


def render_page(slug=""):
    """index.html'ди Google үчүн керектүү теги менен жөнөтөт (canonical, сайттын аты, текшерүү коду)."""
    page = open(os.path.join(STATIC, "index.html"), encoding="utf-8").read()
    base = site_url()
    url = base + ("/" + slug if slug else "/")
    ld = json.dumps({"@context": "https://schema.org", "@type": "WebSite", "name": SITE_NAME,
                     "alternateName": ["Физика жана информатика кафедрасы", "Кафедра физики и информатики",
                                       "Department of Physics and Informatics"], "url": base + "/"},
                    ensure_ascii=False).replace("<", "\\u003c")
    parts = [
        '<link rel="canonical" href="%s">' % html.escape(url),
        '<meta property="og:url" content="%s">' % html.escape(url),
        '<meta property="og:site_name" content="%s">' % html.escape(SITE_NAME),
        '<script type="application/ld+json">%s</script>' % ld,
    ]
    token = os.environ.get("GOOGLE_VERIFICATION")
    if token:
        parts.append('<meta name="google-site-verification" content="%s">' % html.escape(token))
    page = page.replace("<!--SERVER_HEAD-->", "\n".join(parts), 1)
    if slug in TITLES:
        page = re.sub(r"<title>.*?</title>", "<title>%s</title>" % html.escape(TITLES[slug]), page, count=1, flags=re.S)
    resp = Response(page, mimetype="text/html")
    if PRIVATE or slug in PRIVATE_SLUGS or PROFILE_RE.match(slug or ""):
        resp.headers["X-Robots-Tag"] = "noindex"
    return resp


@app.get("/")
def index():
    return render_page("")


@app.get("/<slug>")
def page(slug):
    if slug in TITLES or slug in PRIVATE_SLUGS or PROFILE_RE.match(slug):
        return render_page(slug)
    abort(404)


@app.get("/sitemap.xml")
def sitemap():
    base = site_url()
    urls = [base + "/"] + [base + "/" + k for k in TITLES if k]
    xml = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
    xml += "".join("  <url><loc>%s</loc></url>\n" % html.escape(u) for u in urls) + "</urlset>\n"
    return Response(xml, mimetype="application/xml")


@app.get("/logo.jpg")
def logo():
    return send_from_directory(STATIC, "logo.jpg")


@app.get("/robots.txt")
def robots():
    if PRIVATE:
        return "User-agent: *\nDisallow: /\n", 200, {"Content-Type": "text/plain; charset=utf-8"}
    body = "User-agent: *\nAllow: /\nDisallow: /api/\nDisallow: /uploads/\nDisallow: /cabinet\nDisallow: /login\nDisallow: /users\nDisallow: /invites\n"
    body += "Sitemap: %s/sitemap.xml\n" % site_url()
    return body, 200, {"Content-Type": "text/plain; charset=utf-8"}


@app.get("/uploads/<path:name>")
def uploaded(name):
    if not re.match(r"^[A-Za-z0-9_.\-]+$", name):
        abort(404)
    if PRIVATE and not current_user():
        abort(401)
    ext = name.rsplit(".", 1)[-1].lower()
    return send_from_directory(UPLOADS, name, as_attachment=ext not in INLINE_EXT)


# ---------- API ----------
@app.get("/api/ping")
def ping():
    return jsonify({"ok": True, "app": "kafedra"})


@app.get("/api/all")
def api_all():
    if PRIVATE and not current_user():
        return fail("login", 401)
    return jsonify({c: all_docs(c) for c in COLLECTIONS})


def report_csv_text(year, rep):
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["year", "category", "place", "full_name", "points", "works", "role_or_group"])
    for e in rep.get("teachers", []):
        w.writerow([year, "teacher", e["place"], e["name"], e["score"], e["works"], e.get("rank") or "teacher"])
    for e in rep.get("students", []):
        w.writerow([year, "student", e["place"], e["name"], e["score"], e["works"],
                    " ".join(x for x in (e.get("level"), e.get("form"), e.get("course"), e.get("group")) if x)])
    return "\ufeff" + out.getvalue()


@app.get("/api/reports/<year>.csv")
def report_csv(year):
    rep = get_doc("reports", year) if YEAR_RE.match(year) else None
    if not rep:
        abort(404)
    return (report_csv_text(year, rep), 200,
            {"Content-Type": "text/csv; charset=utf-8",
             "Content-Disposition": 'attachment; filename="report-%s.csv"' % year})


def csv_text(header, rows):
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(header)
    w.writerows(rows)
    return "\ufeff" + out.getvalue()


@app.get("/api/export")
def api_export():
    """Бардык маалыматты ZIP кылып жүктөйт (методист же кафедра башчысы гана). Паролдор киргизилбейт."""
    me = current_user()
    if not is_staff(me):
        return fail("forbidden", 403)
    data = {c: all_docs(c) for c in COLLECTIONS}
    names = {a["id"]: a["name"] for a in data["accounts"]}
    tmp = tempfile.SpooledTemporaryFile(max_size=64 * 1024 * 1024)
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("data.json", json.dumps(data, ensure_ascii=False, indent=1))
        z.writestr("accounts.csv", csv_text(
            ["id", "role", "name", "rank", "position", "degree", "level", "form", "course", "group", "direction"],
            [[a["id"], a.get("role"), a.get("name"), a.get("rank", ""), a.get("position", ""), a.get("degree", ""),
              a.get("level", ""), a.get("form", ""), a.get("course", ""), a.get("group", ""), a.get("direction", "")]
             for a in data["accounts"]]))
        z.writestr("posts.csv", csv_text(
            ["id", "academic_year", "type", "title", "author", "description", "url", "files", "date"],
            [[p["id"], p.get("ay", ""), p.get("type"), p.get("title"), names.get(p.get("ownerId"), ""),
              p.get("desc", ""), p.get("url", ""), "; ".join(f.get("name", "") for f in p.get("files", [])),
              datetime.datetime.fromtimestamp((p.get("ts") or 0) / 1000).strftime("%Y-%m-%d")]
             for p in data["posts"]]))
        z.writestr("history.csv", csv_text(
            ["section", "year", "title", "description"],
            [[h.get("section"), h.get("year"), h.get("title"), h.get("desc", "")] for h in data["history"]]))
        z.writestr("graduates.csv", csv_text(["year", "graduates"], [[g["year"], g["n"]] for g in data["grads"]]))
        for r in data["reports"]:
            z.writestr("reports/report-%s.csv" % r["year"], report_csv_text(r["year"], r))
        done = set()
        for p in data["posts"]:
            for f in p.get("files", []):
                name = os.path.basename(f.get("url", ""))
                path = os.path.join(UPLOADS, name)
                if name and name not in done and os.path.isfile(path):
                    done.add(name)
                    z.write(path, "uploads/" + name)
    tmp.seek(0)
    return send_file(tmp, mimetype="application/zip", as_attachment=True,
                     download_name="kafedra-export-%s.zip" % time.strftime("%Y%m%d"))


@app.get("/api/invites")
def invites_list():
    if not is_staff(current_user()):
        return fail("forbidden", 403)
    rows = db().execute("SELECT * FROM invites ORDER BY created_at DESC LIMIT 500").fetchall()
    return jsonify({"invites": [invite_view(r) for r in rows]})


@app.post("/api/invites")
def invites_create():
    me = current_user()
    if not is_staff(me):
        return fail("forbidden", 403)
    body = request.get_json(silent=True) or {}
    role = body.get("role")
    if role not in ("student", "teacher"):
        return fail("invalid")
    max_uses = to_int(body.get("maxUses"), 1, 500) or 1
    days = to_int(body.get("days"), 1, 365) or 14
    now = int(time.time() * 1000)
    code = "".join(secrets.choice(CODE_ALPHABET) for _ in range(8))
    db().execute(
        "INSERT INTO invites(code,role,note,max_uses,uses,created_by,created_at,expires_at) VALUES(?,?,?,?,0,?,?,?)",
        (code, role, clean(body.get("note"), 80), max_uses, me["id"], now, now + days * 86400 * 1000))
    db().commit()
    return jsonify({"code": show_code(code)})


@app.delete("/api/invites/<code>")
def invites_revoke(code):
    if not is_staff(current_user()):
        return fail("forbidden", 403)
    db().execute("UPDATE invites SET revoked=1 WHERE code=?", (norm_code(code),))
    db().commit()
    return jsonify({"ok": True})


@app.get("/api/me")
def api_me():
    return jsonify({"account": current_user()})


@app.post("/api/register")
def api_register():
    if throttled():
        return fail("throttled", 429)
    body = request.get_json(silent=True) or {}
    src = body.get("account") or {}
    password = str(body.get("password") or "")
    name = re.sub(r"\s+", " ", clean(src.get("name"), 80))
    role = src.get("role")
    if role not in ("student", "teacher") or len(name.split(" ")) < 2 or len(password) < 6 or len(password) > 200:
        return fail("invalid")
    rank = "teacher"
    staff_req = role == "teacher" and src.get("rank") in ("methodist", "head")
    if staff_req:
        if not hmac.compare_digest(str(body.get("code") or ""), STAFF_CODE):
            return fail("code", 403)
        rank = src["rank"]
    acc_id = account_id(name)
    if get_doc("accounts", acc_id):
        return fail("dup", 409)
    invite = None
    if not staff_req:
        invite = norm_code(body.get("invite"))
        now = int(time.time() * 1000)
        cur = db().execute(
            "UPDATE invites SET uses=uses+1 WHERE code=? AND role=? AND revoked=0 AND uses<max_uses "
            "AND (expires_at IS NULL OR expires_at>?)", (invite, role, now))
        if len(invite) != 8 or cur.rowcount != 1:
            db().rollback()
            return fail("invite", 403)
    acc = {"role": role, "name": name, "ts": int(time.time() * 1000)}
    if role == "student":
        acc.update(student_fields(src))
    else:
        acc.update(teacher_fields(src))
        acc["rank"] = rank
    db().execute("INSERT INTO creds(id,hash) VALUES(?,?)", (acc_id, generate_password_hash(password)))
    if invite:
        row = db().execute("SELECT used_by FROM invites WHERE code=?", (invite,)).fetchone()
        used = json.loads(row["used_by"] or "[]") + [acc_id]
        db().execute("UPDATE invites SET used_by=? WHERE code=?", (json.dumps(used), invite))
    acc = put_doc("accounts", acc_id, acc)
    session.clear()
    session["uid"] = acc_id
    return jsonify({"account": acc})


@app.post("/api/login")
def api_login():
    if throttled():
        return fail("throttled", 429)
    body = request.get_json(silent=True) or {}
    acc_id = account_id(clean(body.get("name"), 80))
    row = db().execute("SELECT hash FROM creds WHERE id=?", (acc_id,)).fetchone()
    acc = get_doc("accounts", acc_id)
    if not row or not acc or not check_password_hash(row["hash"], str(body.get("password") or "")):
        return fail("wrong", 401)
    session.clear()
    session["uid"] = acc_id
    return jsonify({"account": acc})


@app.post("/api/logout")
def api_logout():
    session.clear()
    return jsonify({"ok": True})


@app.put("/api/<col>/<doc_id>")
def api_put(col, doc_id):
    if col not in COLLECTIONS or not ID_RE.match(doc_id):
        abort(404)
    me = current_user()
    if not me:
        return fail("forbidden", 401)
    src = request.get_json(silent=True)
    if not isinstance(src, dict):
        return fail("invalid")

    if col == "accounts":
        if doc_id != me["id"]:
            return fail("forbidden", 403)
        # аты, ролу жана даражасы (rank) бул жерден өзгөрбөйт
        acc = {k: me[k] for k in ("role", "name", "ts", "rank") if k in me}
        acc.update(student_fields(src) if me["role"] == "student" else teacher_fields(src))
        photo = src.get("photo")
        if isinstance(photo, str) and photo.startswith("data:image/") and len(photo) < 200_000:
            acc["photo"] = photo
        elif me.get("photo") and "photo" not in src:
            acc["photo"] = me["photo"]
        return jsonify(put_doc("accounts", doc_id, acc))

    if col == "posts":
        old = get_doc("posts", doc_id)
        if old and old.get("ownerId") != me["id"]:
            return fail("forbidden", 403)
        ptype = src.get("type")
        title = clean(src.get("title"), 160)
        if ptype not in ALLOW[me["role"]] or not title:
            return fail("invalid")
        post = {
            "ownerId": me["id"],
            "type": ptype,
            "title": title,
            "desc": clean(src.get("desc"), 1500),
            "url": src["url"] if isinstance(src.get("url"), str) and src["url"].startswith("https://") and len(src["url"]) < 500 else "",
            "ts": (old or {}).get("ts") or int(time.time() * 1000),
            "ay": (old or {}).get("ay") or current_year(),
        }
        if ptype == "practice":
            try:
                progress = max(0, min(100, int(src.get("progress") or 0)))
            except (TypeError, ValueError):
                progress = 0
            post.update(place=clean(src.get("place"), 140), period=clean(src.get("period"), 60), progress=progress)
        files = []
        for f in (src.get("files") or [])[:10]:
            if isinstance(f, dict) and FILE_URL_RE.match(str(f.get("url") or "")):
                files.append({"id": clean(f.get("id"), 80), "name": clean(f.get("name"), 120),
                              "size": int(f.get("size") or 0), "url": f["url"]})
        if files:
            post["files"] = files
        return jsonify(put_doc("posts", doc_id, post))

    # history / grads / reports — методист же кафедра башчысы гана
    if not is_staff(me):
        return fail("forbidden", 403)
    if col == "reports":
        if not YEAR_RE.match(doc_id) or src.get("year") != doc_id:
            return fail("invalid")
        if get_doc("reports", doc_id):
            return fail("exists", 409)  # жабылган отчет өзгөрбөйт
        report = clean_report(src, doc_id)
        report["closedBy"] = me["id"]
        return jsonify(put_doc("reports", doc_id, report))
    if col == "history":
        title = clean(src.get("title"), 140)
        if not title or src.get("section") not in SECTIONS:
            return fail("invalid")
        old = get_doc("history", doc_id)
        return jsonify(put_doc("history", doc_id, {
            "section": src["section"], "year": clean(src.get("year"), 30), "title": title,
            "desc": clean(src.get("desc"), 800), "ts": (old or {}).get("ts") or int(time.time() * 1000),
        }))
    try:
        year, n = int(src.get("year")), int(src.get("n"))
    except (TypeError, ValueError):
        return fail("invalid")
    if not (1950 <= year <= 2100) or n < 0 or doc_id != str(year):
        return fail("invalid")
    return jsonify(put_doc("grads", doc_id, {"year": year, "n": n}))


@app.delete("/api/<col>/<doc_id>")
def api_delete(col, doc_id):
    if col not in COLLECTIONS or not ID_RE.match(doc_id):
        abort(404)
    me = current_user()
    if not me:
        return fail("forbidden", 401)

    if col == "posts":
        post = get_doc("posts", doc_id)
        if post and post.get("ownerId") != me["id"] and not is_staff(me):
            return fail("forbidden", 403)
        del_doc("posts", doc_id)
        return jsonify({"ok": True})

    if not is_staff(me):
        return fail("forbidden", 403)
    if col == "reports" and me.get("rank") != "head":
        return fail("forbidden", 403)

    if col == "accounts":
        target = get_doc("accounts", doc_id)
        if not target:
            return jsonify({"ok": True})
        if doc_id == me["id"]:
            return fail("forbidden", 403)
        if target.get("rank") == "head" and me.get("rank") != "head":
            return fail("forbidden", 403)
        for p in all_docs("posts"):
            if p.get("ownerId") == doc_id:
                del_doc("posts", p["id"])
        db().execute("DELETE FROM creds WHERE id=?", (doc_id,))
        del_doc("accounts", doc_id)
        return jsonify({"ok": True})

    del_doc(col, doc_id)
    return jsonify({"ok": True})


@app.post("/api/upload")
def api_upload():
    me = current_user()
    if not me:
        return fail("forbidden", 401)
    f = request.files.get("file")
    if not f or not f.filename:
        return fail("invalid")
    ext = f.filename.rsplit(".", 1)[-1].lower() if "." in f.filename else ""
    if ext not in ALLOWED_EXT:
        return fail("unsupported file type: ." + ext)
    stored = secrets.token_hex(8) + "." + ext
    path = os.path.join(UPLOADS, stored)
    f.save(path)
    return jsonify({"id": stored, "name": clean(os.path.basename(f.filename), 120),
                    "size": os.path.getsize(path), "url": "/uploads/" + stored})


@app.errorhandler(413)
def too_big(_e):
    return fail("file too large (max 16 MB)", 413)


def backup():
    """Толук резерв (база + файлдар + сырлар): python server.py backup"""
    import shutil
    stamp = time.strftime("%Y%m%d-%H%M")
    os.makedirs(os.path.join(BASE, "backups"), exist_ok=True)
    with tempfile.TemporaryDirectory() as stage:
        src = sqlite3.connect(DB_PATH)
        dst = sqlite3.connect(os.path.join(stage, "kafedra.db"))
        src.backup(dst)  # иштеп жаткан базадан да таза көчүрмө алат
        dst.close()
        src.close()
        if os.path.isdir(UPLOADS):
            shutil.copytree(UPLOADS, os.path.join(stage, "uploads"))
        for f in ("secret.key", "staff_code.txt"):
            if os.path.exists(os.path.join(DATA, f)):
                shutil.copy(os.path.join(DATA, f), stage)
        out = shutil.make_archive(os.path.join(BASE, "backups", "kafedra-" + stamp), "zip", stage)
    print("Резерв даяр:", out)
    print("Калыбына келтирүү: zip'ти ачып, ичиндегини data/ папкасына салыңыз.")


init_db()

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "backup":
        backup()
        sys.exit(0)
    print("=" * 60)
    print(" Кафедра коду (методист / мүдүр болуп катталуу үчүн):", STAFF_CODE)
    print(" Сайт: http://127.0.0.1:%s" % os.environ.get("PORT", "5000"))
    print("=" * 60)
    app.run(host=os.environ.get("HOST", "127.0.0.1"), port=int(os.environ.get("PORT", "5000")))
