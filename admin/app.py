import math
import os
from pathlib import Path
import re
import sqlite3
from typing import Any, Dict, List, Optional
from urllib.parse import quote, urlparse

from fastapi import FastAPI, Query, Request
from fastapi.responses import HTMLResponse, RedirectResponse, Response
from fastapi.staticfiles import StaticFiles
from fastapi.templating import Jinja2Templates

ADMIN_DIR = Path(__file__).resolve().parent
PROJECT_ROOT = ADMIN_DIR.parent
DATABASE_PATH = Path(
    os.environ.get("ADMIN_DATABASE_PATH")
    or (PROJECT_ROOT / "backend" / "yangon_zoo.db")
).resolve()
HOST = os.environ.get("ADMIN_HOST", "127.0.0.1")
PORT = int(os.environ.get("ADMIN_PORT", "3300"))

TABLES: List[str] = [
    "animals",
    "kid_learning_modules",
    "users",
    "visited_animals",
    "recognition_logs",
    "chat_logs",
]

TABLE_LABELS: Dict[str, str] = {
    "animals": "Animals",
    "kid_learning_modules": "Kids learning",
    "users": "Users",
    "visited_animals": "Visited records",
    "recognition_logs": "Recognition logs",
    "chat_logs": "Chat logs",
}

TABLE_DESCRIPTIONS: Dict[str, str] = {
    "animals": "Manage animal profiles and the content shown to visitors.",
    "kid_learning_modules": (
        "Edit animal stories, quizzes, explanations, and badges."
    ),
    "users": "Manage visitor and staff accounts.",
    "visited_animals": "Review and manage visitor animal-visit records.",
    "recognition_logs": "Manage image recognition history and results.",
    "chat_logs": "Manage chatbot question and response history.",
}

SENSITIVE_COLUMNS = {"password"}
PAGE_SIZE = 40

if not DATABASE_PATH.exists():
  raise FileNotFoundError(f"Zoo database was not found at {DATABASE_PATH}")


def get_db() -> sqlite3.Connection:
  conn = sqlite3.connect(str(DATABASE_PATH))
  conn.row_factory = sqlite3.Row
  conn.execute("PRAGMA foreign_keys = ON;")
  conn.execute("PRAGMA busy_timeout = 5000;")
  return conn


def quote_id(identifier: str) -> str:
  return '"' + str(identifier).replace('"', '""') + '"'


def get_table_info(conn: sqlite3.Connection, table: str) -> Dict[str, Any]:
  if table not in TABLES:
    raise KeyError("That database table is not available in this portal.")

  raw_cols = conn.execute(
      f"PRAGMA table_info({quote_id(table)})"
  ).fetchall()
  if not raw_cols:
    raise KeyError("The selected table does not exist in the database.")

  columns: List[Dict[str, Any]] = [dict(c) for c in raw_cols]
  raw_fks = conn.execute(
      f"PRAGMA foreign_key_list({quote_id(table)})"
  ).fetchall()
  foreign_keys: List[Dict[str, Any]] = [dict(fk) for fk in raw_fks]
  primary_key = next((c["name"] for c in columns if c.get("pk") == 1), "id")

  return {
      "name": table,
      "label": TABLE_LABELS[table],
      "description": TABLE_DESCRIPTIONS[table],
      "columns": columns,
      "primaryKey": primary_key,
      "foreignKeys": foreign_keys,
  }


def get_all_table_info(conn: sqlite3.Connection) -> List[Dict[str, Any]]:
  return [get_table_info(conn, t) for t in TABLES]


def get_label_column(info: Dict[str, Any]) -> Optional[str]:
  preferred = ["name_en", "full_name", "username", "slug", "filename"]
  col_names = {c["name"] for c in info["columns"]}
  return next((name for name in preferred if name in col_names), None)


def get_foreign_options(
    conn: sqlite3.Connection, fk: Dict[str, Any]
) -> List[Dict[str, Any]]:
  parent_info = get_table_info(conn, fk["table"])
  parent_key = fk.get("to") or parent_info["primaryKey"]
  label_col = get_label_column(parent_info)

  sql = (
      f"SELECT {quote_id(parent_key)} AS value"
      f"{f', {quote_id(label_col)} AS label' if label_col else ''} "
      f"FROM {quote_id(fk['table'])} ORDER BY {quote_id(parent_key)}"
  )
  rows = conn.execute(sql).fetchall()
  options: List[Dict[str, Any]] = []
  for r in rows:
    val = r["value"]
    lbl = f"{r['label']} (#{val})" if label_col else f"#{val}"
    options.append({"value": val, "label": lbl})
  return options


def get_field_value(value: Any, column: Dict[str, Any]) -> Any:
  if value is None:
    return ""
  col_type = str(column.get("type") or "").upper()
  if "DATE" in col_type and value:
    return str(value).replace(" ", "T")[:16]
  return value


def format_display_value(value: Any, column: Dict[str, Any]) -> str:
  if column["name"] in SENSITIVE_COLUMNS:
    return "••••••"
  if value is None or value == "":
    return "—"
  col_type = str(column.get("type") or "").upper()
  if "BOOL" in col_type:
    return "Yes" if bool(value) else "No"
  return str(value)


def format_title_label(col_name: str) -> str:
  if col_name == "id":
    return "Record ID"
  spaced = col_name.replace("_", " ")
  return re.sub(r"\b\w", lambda m: m.group(0).upper(), spaced)


def is_long_text_field(column: Dict[str, Any]) -> bool:
  col_type = str(column.get("type") or "").upper()
  name = str(column.get("name") or "")
  markers = (
      "script",
      "explanation",
      "question",
      "options",
      "diet_",
      "habitat_",
      "story_",
      "response",
      "query",
  )
  return "TEXT" in col_type or any(k in name for k in markers)


def is_decimal_number(column: Dict[str, Any]) -> bool:
  col_type = str(column.get("type") or "").upper()
  return any(t in col_type for t in ("REAL", "FLOAT", "DOUBLE"))


def is_integer_or_number(column: Dict[str, Any]) -> bool:
  col_type = str(column.get("type") or "").upper()
  return any(t in col_type for t in ("INT", "REAL", "FLOAT", "DOUBLE"))


def is_boolean_field(column: Dict[str, Any]) -> bool:
  return "BOOL" in str(column.get("type") or "").upper()


def is_date_field(column: Dict[str, Any]) -> bool:
  return "DATE" in str(column.get("type") or "").upper()


def parse_field_value(
    raw_value: Any, column: Dict[str, Any]
) -> Dict[str, Any]:
  if raw_value is None:
    return {"value": None, "provided": False}

  if raw_value == "":
    if (
        column.get("notnull")
        and column.get("dflt_value") is None
        and column.get("pk") != 1
    ):
      return {"error": f"{column['name']} is required."}
    return {"value": None, "provided": True}

  col_type = str(column.get("type") or "").upper()
  text_val = str(raw_value)

  if "BOOL" in col_type:
    if text_val not in ("0", "1"):
      return {"error": f"{column['name']} must be true or false."}
    return {"value": int(text_val), "provided": True}

  if "INT" in col_type:
    try:
      num = int(text_val)
      return {"value": num, "provided": True}
    except ValueError:
      return {"error": f"{column['name']} must be a whole number."}

  if any(t in col_type for t in ("REAL", "FLOAT", "DOUBLE")):
    try:
      num = float(text_val)
      if not math.isfinite(num):
        return {"error": f"{column['name']} must be a valid number."}
      return {"value": num, "provided": True}
    except ValueError:
      return {"error": f"{column['name']} must be a valid number."}

  if "DATE" in col_type and "T" in text_val:
    return {"value": text_val.replace("T", " "), "provided": True}

  return {"value": raw_value, "provided": True}


def collect_form_values(
    info: Dict[str, Any], form_data: Dict[str, Any], is_edit: bool
) -> Dict[str, Any]:
  values: Dict[str, Any] = {}
  for column in info["columns"]:
    if is_edit and column.get("pk") == 1:
      continue

    col_name = column["name"]
    raw_value = form_data.get(col_name)
    if col_name == "password" and is_edit and raw_value == "":
      continue

    parsed = parse_field_value(raw_value, column)
    if "error" in parsed:
      return {"error": parsed["error"]}
    if parsed.get("provided"):
      values[col_name] = parsed["value"]

  return {"values": values}


def get_table_rows(
    conn: sqlite3.Connection,
    info: Dict[str, Any],
    query: Optional[str],
    page: int,
) -> Dict[str, Any]:
  search_columns = [
      c
      for c in info["columns"]
      if c["name"] not in SENSITIVE_COLUMNS and c["name"] != info["primaryKey"]
  ]
  search = str(query or "").strip()
  where_sql = ""
  params: List[Any] = []

  if search and search_columns:
    clauses = [
        f"CAST({quote_id(c['name'])} AS TEXT) LIKE ?" for c in search_columns
    ]
    where_sql = " WHERE " + " OR ".join(clauses)
    params = [f"%{search}%" for _ in search_columns]

  total_row = conn.execute(
      f"SELECT COUNT(*) AS count FROM {quote_id(info['name'])}{where_sql}",
      params,
  ).fetchone()
  total = int(total_row["count"]) if total_row else 0
  page_count = max(1, math.ceil(total / PAGE_SIZE))
  current_page = min(max(1, page), page_count)
  offset = (current_page - 1) * PAGE_SIZE

  raw_rows = conn.execute(
      f"SELECT * FROM {quote_id(info['name'])}{where_sql} "
      f"ORDER BY {quote_id(info['primaryKey'])} DESC LIMIT ? OFFSET ?",
      [*params, PAGE_SIZE, offset],
  ).fetchall()

  rows: List[Dict[str, Any]] = [dict(r) for r in raw_rows]

  for fk in info["foreignKeys"]:
    fk_col = fk["from"]
    related_ids = list({
        r[fk_col] for r in rows if r.get(fk_col) is not None
    })
    if not related_ids:
      continue

    related_info = get_table_info(conn, fk["table"])
    related_key = fk.get("to") or related_info["primaryKey"]
    label_col = get_label_column(related_info)
    if not label_col:
      continue

    placeholders = ", ".join("?" for _ in related_ids)
    label_rows = conn.execute(
        f"SELECT {quote_id(related_key)} AS value, {quote_id(label_col)} AS label "
        f"FROM {quote_id(fk['table'])} WHERE {quote_id(related_key)} IN ({placeholders})",
        related_ids,
    ).fetchall()
    label_map = {str(lr["value"]): lr["label"] for lr in label_rows}

    for r in rows:
      key_str = str(r.get(fk_col))
      r[f"{fk_col}_label"] = label_map.get(key_str)

  return {
      "rows": rows,
      "total": total,
      "page": current_page,
      "pageCount": page_count,
      "pageSize": PAGE_SIZE,
      "search": search,
  }


def get_counts(conn: sqlite3.Connection) -> Dict[str, int]:
  counts: Dict[str, int] = {}
  for table in TABLES:
    row = conn.execute(
        f"SELECT COUNT(*) AS count FROM {quote_id(table)}"
    ).fetchone()
    counts[table] = int(row["count"]) if row else 0
  return counts


def friendly_db_error(err: Exception) -> str:
  msg = str(err or "")
  if "UNIQUE constraint failed" in msg:
    return "A record already uses one of these unique values."
  if "FOREIGN KEY constraint failed" in msg:
    return (
        "This change is blocked by related records. Remove or update those"
        " related records first."
    )
  if "constraint failed" in msg:
    return (
        "The change violates a database rule. Check required fields and unique"
        " values."
    )
  return "The database could not complete this request."


def same_origin_ok(request: Request) -> bool:
  origin = (request.headers.get("origin") or "").strip()
  host = (request.headers.get("host") or "").strip()
  if not origin or origin.lower() == "null" or not host:
    return True
  try:
    parsed = urlparse(origin)
    origin_netloc = parsed.netloc
    if origin_netloc == host:
      return True

    def normalize_local(addr: str) -> str:
      if ":" in addr:
        h, p = addr.rsplit(":", 1)
        h = "127.0.0.1" if h == "localhost" else h
        return f"{h}:{p}"
      return "127.0.0.1" if addr == "localhost" else addr

    return normalize_local(origin_netloc) == normalize_local(host)
  except Exception:
    return False


app = FastAPI(title="Yangon Zoo Admin Portal")
app.mount(
    "/static",
    StaticFiles(directory=str(ADMIN_DIR / "static")),
    name="static",
)
templates = Jinja2Templates(directory=str(ADMIN_DIR / "templates"))

templates.env.filters["url_quote"] = lambda v: quote(str(v or ""))
templates.env.globals["format_title_label"] = format_title_label
templates.env.globals["is_long_text_field"] = is_long_text_field
templates.env.globals["is_decimal_number"] = is_decimal_number
templates.env.globals["is_integer_or_number"] = is_integer_or_number
templates.env.globals["is_boolean_field"] = is_boolean_field
templates.env.globals["is_date_field"] = is_date_field


@app.middleware("http")
async def security_headers_middleware(request: Request, call_next):
  response: Response = await call_next(request)
  response.headers["X-Content-Type-Options"] = "nosniff"
  response.headers["X-Frame-Options"] = "DENY"
  response.headers["Referrer-Policy"] = "no-referrer"
  response.headers["Permissions-Policy"] = (
      "camera=(), microphone=(), geolocation=()"
  )
  response.headers["Content-Security-Policy"] = (
      "default-src 'self'; img-src 'self' https: data:; style-src 'self'; "
      "script-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'self'"
  )
  return response


@app.get("/", response_class=RedirectResponse)
async def root_redirect():
  return RedirectResponse(url="/admin/animals", status_code=302)


@app.get("/admin/{table}", response_class=HTMLResponse)
async def list_table_records(
    request: Request,
    table: str,
    q: str = Query(default=""),
    page: int = Query(default=1),
    notice: str = Query(default=""),
):
  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    data = get_table_rows(conn, info, q, page)
    counts = get_counts(conn)
    tables = get_all_table_info(conn)

    return templates.TemplateResponse(
        request,
        "index.html",
        {
            "info": info,
            "rows": data["rows"],
            "total": data["total"],
            "page": data["page"],
            "pageCount": data["pageCount"],
            "pageSize": data["pageSize"],
            "search": data["search"],
            "counts": counts,
            "tables": tables,
            "notice": notice,
            "error": "",
            "formatValue": format_display_value,
        },
    )


@app.get("/admin/{table}/new", response_class=HTMLResponse)
async def new_record_form(request: Request, table: str):
  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    foreign_options = {
        fk["from"]: get_foreign_options(conn, fk)
        for fk in info["foreignKeys"]
    }
    return templates.TemplateResponse(
        request,
        "form.html",
        {
            "info": info,
            "record": {},
            "tables": get_all_table_info(conn),
            "foreignOptions": foreign_options,
            "isEdit": False,
            "error": "",
            "getFieldValue": get_field_value,
        },
    )


@app.get("/admin/{table}/{record_id}/edit", response_class=HTMLResponse)
async def edit_record_form(request: Request, table: str, record_id: str):
  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    row = conn.execute(
        f"SELECT * FROM {quote_id(info['name'])} WHERE {quote_id(info['primaryKey'])} = ?",
        (record_id,),
    ).fetchone()
    if not row:
      return HTMLResponse("Record not found.", status_code=404)

    foreign_options = {
        fk["from"]: get_foreign_options(conn, fk)
        for fk in info["foreignKeys"]
    }
    return templates.TemplateResponse(
        request,
        "form.html",
        {
            "info": info,
            "record": dict(row),
            "tables": get_all_table_info(conn),
            "foreignOptions": foreign_options,
            "isEdit": True,
            "error": "",
            "getFieldValue": get_field_value,
        },
    )


@app.post("/admin/{table}", response_class=HTMLResponse)
async def create_record(request: Request, table: str):
  if not same_origin_ok(request):
    return HTMLResponse(
        "Cross-origin database changes are not allowed.", status_code=403
    )

  form_raw = await request.form()
  form_data = dict(form_raw)

  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    foreign_options = {
        fk["from"]: get_foreign_options(conn, fk)
        for fk in info["foreignKeys"]
    }
    tables = get_all_table_info(conn)

    collected = collect_form_values(info, form_data, is_edit=False)
    if "error" in collected:
      return templates.TemplateResponse(
          request,
          "form.html",
          {
              "info": info,
              "record": form_data,
              "tables": tables,
              "foreignOptions": foreign_options,
              "isEdit": False,
              "error": collected["error"],
              "getFieldValue": get_field_value,
          },
          status_code=400,
      )

    values = collected["values"]
    try:
      if not values:
        conn.execute(f"INSERT INTO {quote_id(info['name'])} DEFAULT VALUES")
      else:
        cols_sql = ", ".join(quote_id(k) for k in values.keys())
        marks_sql = ", ".join("?" for _ in values)
        conn.execute(
            f"INSERT INTO {quote_id(info['name'])} ({cols_sql}) VALUES ({marks_sql})",
            list(values.values()),
        )
      conn.commit()
    except sqlite3.Error as err:
      return templates.TemplateResponse(
          request,
          "form.html",
          {
              "info": info,
              "record": form_data,
              "tables": tables,
              "foreignOptions": foreign_options,
              "isEdit": False,
              "error": friendly_db_error(err),
              "getFieldValue": get_field_value,
          },
          status_code=400,
      )

    return RedirectResponse(
        url=f"/admin/{quote(info['name'])}?notice=created", status_code=303
    )


@app.post("/admin/{table}/{record_id}", response_class=HTMLResponse)
async def update_record(request: Request, table: str, record_id: str):
  if not same_origin_ok(request):
    return HTMLResponse(
        "Cross-origin database changes are not allowed.", status_code=403
    )

  form_raw = await request.form()
  form_data = dict(form_raw)

  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    existing_row = conn.execute(
        f"SELECT * FROM {quote_id(info['name'])} WHERE {quote_id(info['primaryKey'])} = ?",
        (record_id,),
    ).fetchone()
    if not existing_row:
      return HTMLResponse("Record not found.", status_code=404)

    existing_dict = dict(existing_row)
    foreign_options = {
        fk["from"]: get_foreign_options(conn, fk)
        for fk in info["foreignKeys"]
    }
    tables = get_all_table_info(conn)

    collected = collect_form_values(info, form_data, is_edit=True)
    if "error" in collected:
      return templates.TemplateResponse(
          request,
          "form.html",
          {
              "info": info,
              "record": {**existing_dict, **form_data},
              "tables": tables,
              "foreignOptions": foreign_options,
              "isEdit": True,
              "error": collected["error"],
              "getFieldValue": get_field_value,
          },
          status_code=400,
      )

    values = collected["values"]
    try:
      if values:
        assignments = ", ".join(f"{quote_id(k)} = ?" for k in values.keys())
        conn.execute(
            f"UPDATE {quote_id(info['name'])} SET {assignments} "
            f"WHERE {quote_id(info['primaryKey'])} = ?",
            [*values.values(), record_id],
        )
      conn.commit()
    except sqlite3.Error as err:
      return templates.TemplateResponse(
          request,
          "form.html",
          {
              "info": info,
              "record": {**existing_dict, **form_data},
              "tables": tables,
              "foreignOptions": foreign_options,
              "isEdit": True,
              "error": friendly_db_error(err),
              "getFieldValue": get_field_value,
          },
          status_code=400,
      )

    return RedirectResponse(
        url=f"/admin/{quote(info['name'])}?notice=updated", status_code=303
    )


@app.post("/admin/{table}/{record_id}/delete", response_class=HTMLResponse)
async def delete_record(request: Request, table: str, record_id: str):
  if not same_origin_ok(request):
    return HTMLResponse(
        "Cross-origin database changes are not allowed.", status_code=403
    )

  with get_db() as conn:
    try:
      info = get_table_info(conn, table)
    except KeyError:
      return HTMLResponse("Page not found.", status_code=404)

    try:
      cur = conn.execute(
          f"DELETE FROM {quote_id(info['name'])} WHERE {quote_id(info['primaryKey'])} = ?",
          (record_id,),
      )
      conn.commit()
      if cur.rowcount == 0:
        return HTMLResponse("Record not found.", status_code=404)
    except sqlite3.Error as err:
      data = get_table_rows(conn, info, "", 1)
      return templates.TemplateResponse(
          request,
          "index.html",
          {
              "info": info,
              "rows": data["rows"],
              "total": data["total"],
              "page": data["page"],
              "pageCount": data["pageCount"],
              "pageSize": data["pageSize"],
              "search": data["search"],
              "counts": get_counts(conn),
              "tables": get_all_table_info(conn),
              "notice": "",
              "error": friendly_db_error(err),
              "formatValue": format_display_value,
          },
          status_code=409,
      )

    return RedirectResponse(
        url=f"/admin/{quote(info['name'])}?notice=deleted", status_code=303
    )


if __name__ == "__main__":
  import uvicorn

  print(f"Zoo admin portal: http://{HOST}:{PORT}")
  print(f"SQLite database: {DATABASE_PATH}")
  uvicorn.run("app:app", host=HOST, port=PORT, reload=False)