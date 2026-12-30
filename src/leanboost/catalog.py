"""The lemma catalog: every theorem of a checkout and its dependencies, keyed by its normalized statement.

One SQLite file per checkout. A module's rows are always replaced together, and the catalog remembers which
`.olean` each module's rows came from, so reindexing scans only what was rebuilt since.
"""

from __future__ import annotations

import re
import sqlite3
import threading
import time
import zlib
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

# Congruence lemmas Lean realizes on demand (`f.congr_simp`, `f.match_1.congr_eq_1`, `f.hcongr_3`) reappear in
# every module that needs them; they count as internal, not as duplicates.
_REALIZED_CONGR = re.compile(r"\.(?:congr_simp|congr_eq_\d+|hcongr_\d+)$")


class CatalogRow(NamedTuple):
    """One theorem of a built module."""

    module: str
    decl_name: str
    norm_key: str
    source_pkg: str
    kind: str  # 'user', 'priv' (private name) or 'aux' (an internal detail), as `NormScan.classifyDecl` says
    exported: bool  # False for theorems only in the module's `.olean.private`
    algebra_key: int | None = None  # none for an internal detail, an identity, or a statement too large
    general_key: int | None = None  # of a lemma about every ring or the like: what its case for ℝ has too

    @classmethod
    def from_scan_line(cls, line: str) -> CatalogRow:
        """Parse a `Scan.lean stream-scan` row: decl, module, pkg, kind, exported, norm, algebra, general"""
        f = line.rstrip("\n").split("\t")
        if len(f) != 8:
            raise ValueError(f"expected 8 stream-scan columns, got {len(f)}: {line[:200]!r}")
        kind = "aux" if _REALIZED_CONGR.search(f[0]) else f[3]
        return cls(f[1], f[0], f[5], f[2], kind, f[4] == "1", *(int(k) if k else None for k in f[6:8]))


class ModuleFile(NamedTuple):
    """A built module, and the stamp of its `.olean` that says whether its rows are current."""

    module: str
    package: str
    olean: Path

    def stamp(self) -> tuple[int, int]:
        st = self.olean.stat()
        return st.st_mtime_ns, st.st_size


# Which algebra keys a catalog holds: its `user_version`. Changes with the code that computes them.
_KEY_SOURCE = Path(__file__).resolve().parent / "scan" / "AlgebraValue.lean"
ALGEBRA_KEYS = zlib.crc32(_KEY_SOURCE.read_bytes()) & 0x7FFFFFFF or 1


class Catalog:
    def __init__(self, db_path: Path, home_package: str = "", *, read_only: bool = False) -> None:
        """`home_package`'s theorems are listed after its dependencies' ones: reuse comes first. A read-only
        catalog is one built elsewhere (another checkout's, a shared one) with the same `catalog` table."""
        self.db_path = db_path
        self.home_package = home_package
        self._lock = threading.Lock()
        if read_only:
            self._conn = sqlite3.connect(f"{db_path.resolve().as_uri()}?mode=ro", uri=True, check_same_thread=False)
            self._conn.row_factory = sqlite3.Row
            return
        db_path.parent.mkdir(parents=True, exist_ok=True)
        self._conn = sqlite3.connect(str(db_path), check_same_thread=False)
        self._conn.row_factory = sqlite3.Row
        with self._lock:
            self._conn.execute("PRAGMA journal_mode=WAL")
            self._conn.execute("PRAGMA synchronous=NORMAL")
            self._conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS modules (
                    module TEXT PRIMARY KEY,
                    package TEXT NOT NULL,
                    olean TEXT NOT NULL,
                    mtime_ns INTEGER NOT NULL,
                    size INTEGER NOT NULL,
                    scanned_at REAL NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS catalog (
                    module TEXT NOT NULL REFERENCES modules(module),
                    decl_name TEXT NOT NULL,
                    norm_key TEXT NOT NULL,
                    source_pkg TEXT NOT NULL,
                    kind TEXT NOT NULL CHECK (kind IN ('user', 'priv', 'aux')),
                    exported INTEGER NOT NULL,
                    algebra_key INTEGER,
                    general_key INTEGER,
                    PRIMARY KEY (module, decl_name)
                ) WITHOUT ROWID;
                CREATE INDEX IF NOT EXISTS idx_catalog_norm_key ON catalog(norm_key);
                CREATE INDEX IF NOT EXISTS idx_catalog_decl_name ON catalog(decl_name);
                """
            )
            columns = {r["name"] for r in self._conn.execute("PRAGMA table_info(catalog)")}
            for key in ("algebra_key", "general_key"):
                if key not in columns:
                    self._conn.execute(f"ALTER TABLE catalog ADD COLUMN {key} INTEGER")  # from before 0.12
                self._conn.execute(f"CREATE INDEX IF NOT EXISTS idx_catalog_{key} ON catalog({key}) "
                                   f"WHERE {key} IS NOT NULL")
            self._conn.commit()

    def close(self) -> None:
        with self._lock:
            self._conn.close()

    def has_algebra_keys(self) -> bool:
        """Whether the catalog's algebra keys are those that a session computes now."""
        with self._lock:
            return self._conn.execute("PRAGMA user_version").fetchone()[0] == ALGEBRA_KEYS

    def stale(self, built: Iterable[ModuleFile]) -> list[ModuleFile]:
        """The built modules whose rows are missing or come from another `.olean` than the one there now;
        all of them if their algebra keys are missing or out of date."""
        if not self.has_algebra_keys():
            return list(built)
        with self._lock:
            known = {r["module"]: (r["olean"], r["mtime_ns"], r["size"])
                     for r in self._conn.execute("SELECT module, olean, mtime_ns, size FROM modules")}
        return [m for m in built if known.get(m.module) != (str(m.olean), *m.stamp())]

    def modules(self) -> set[str]:
        with self._lock:
            return {r[0] for r in self._conn.execute("SELECT module FROM modules")}

    def replace_modules(self, scanned: Iterable[ModuleFile], rows: Iterable[CatalogRow]) -> int:
        """Make each scanned module hold exactly its `rows`, in one transaction.

        Rows from an earlier scan are dropped, so a theorem that was renamed or deleted stops answering
        lookups. Rerunning with the same input converges.
        """
        mods = {m.module: m for m in scanned}
        inserted = 0

        def checked() -> Iterable[tuple[Any, ...]]:
            nonlocal inserted
            for r in rows:
                if r.module not in mods:
                    raise ValueError(f"row {r.decl_name} belongs to {r.module}, outside the replaced modules")
                inserted += 1
                yield (*r[:5], int(r.exported), r.algebra_key, r.general_key)

        now = time.time()
        with self._lock:
            try:
                if self._conn.execute("PRAGMA user_version").fetchone()[0] != ALGEBRA_KEYS:
                    # Modules not scanned now stay without algebra keys, and stale, until they are.
                    self._conn.execute("UPDATE catalog SET algebra_key = NULL, general_key = NULL "
                                       "WHERE algebra_key IS NOT NULL")
                    self._conn.execute("UPDATE modules SET mtime_ns = 0")
                    self._conn.execute(f"PRAGMA user_version = {ALGEBRA_KEYS}")
                self._conn.executemany("DELETE FROM catalog WHERE module = ?", ((m,) for m in sorted(mods)))
                self._conn.executemany(
                    "INSERT OR REPLACE INTO modules VALUES (?, ?, ?, ?, ?, ?)",
                    ((m.module, m.package, str(m.olean), *m.stamp(), now) for m in mods.values()),
                )
                self._conn.executemany("INSERT INTO catalog VALUES (?, ?, ?, ?, ?, ?, ?, ?)", checked())
                self._conn.commit()
            except BaseException:
                self._conn.rollback()
                raise
        return inserted

    def drop_modules(self, modules: Iterable[str]) -> None:
        """Forget modules that are no longer built."""
        names = [(m,) for m in sorted(set(modules))]
        with self._lock:
            self._conn.executemany("DELETE FROM catalog WHERE module = ?", names)
            self._conn.executemany("DELETE FROM modules WHERE module = ?", names)
            self._conn.commit()

    def _query(self, where: str, params: tuple[Any, ...], limit: int | None = None) -> list[dict[str, Any]]:
        sql = f"""
            SELECT decl_name, module, source_pkg, kind, exported, norm_key, COUNT(*) OVER () AS total
            FROM catalog WHERE {where}
            ORDER BY (source_pkg = ?), CASE kind WHEN 'user' THEN 0 WHEN 'priv' THEN 1 ELSE 2 END,
                     length(decl_name), decl_name, module
        """
        if limit is not None:
            sql += f" LIMIT {int(limit)}"
        with self._lock:
            return [dict(r) for r in self._conn.execute(sql, (*params, self.home_package)).fetchall()]

    def by_keys(self, norm_keys: list[str]) -> list[dict[str, Any]]:
        """Every theorem whose statement has one of `norm_keys` (one statement's keys under each universe order)."""
        return self._query(f"norm_key IN ({','.join('?' * len(norm_keys))})", tuple(norm_keys))

    def by_algebra_key(self, key: int) -> list[dict[str, Any]]:
        """Every theorem that says the same up to ring arithmetic and the order of its variables and hypotheses."""
        return self._query("algebra_key = ?", (key,))

    def by_general_keys(self, keys: list[int]) -> list[dict[str, Any]]:
        """Every lemma about all rings, ordered fields or the like whose case for one type has one of these keys."""
        return self._query(f"general_key IN ({','.join('?' * len(keys))})", tuple(keys))

    def in_module(self, module: str) -> list[dict[str, Any]]:
        return self._query("module = ?", (module,))

    def by_name(self, substring: str, limit: int = 50) -> list[dict[str, Any]]:
        """Theorems whose name contains `substring` (ASCII case-insensitive); each row carries `total`."""
        escaped = substring.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        return self._query("decl_name LIKE ? ESCAPE '\\'", (f"%{escaped}%",), limit)

    def empty(self) -> bool:
        with self._lock:
            return self._conn.execute("SELECT 1 FROM catalog LIMIT 1").fetchone() is None

    def counts(self) -> dict[str, int]:
        with self._lock:
            mods = self._conn.execute("SELECT COUNT(*) FROM modules").fetchone()[0]
            thms = self._conn.execute("SELECT COUNT(*) FROM catalog").fetchone()[0]
        return {"modules": int(mods), "theorems": int(thms)}
