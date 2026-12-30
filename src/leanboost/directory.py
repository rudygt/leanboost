"""Experimental local index of proof fragments, independent of the statement catalog."""
from __future__ import annotations

import argparse
import gzip
import json
import sqlite3
import subprocess
import tempfile
from collections.abc import Iterable
from contextlib import closing
from pathlib import Path

from .lemmas import _lean_build, built_modules, lean_tool_env, scan_binary, scan_manifest
from .proof_graph import Graph, Skip, bindings, describe, head, pack, parse
from .toolchain import toolchain_sysroot

# Local let bindings can also be ordinary data. Restrict default retrieval to
# common predicates. This is a syntactic filter, not a proof of Prop-ness.
PREDICATES = frozenset("LE.le LT.lt GE.ge GT.gt Eq Ne Not And Or Iff Membership.mem Dvd.dvd "
                       "Nat.Prime Filter.Tendsto Set.Subset IsUnit".split())

SCHEMA = """
CREATE TABLE IF NOT EXISTS proof_sources (
    project TEXT PRIMARY KEY, revision TEXT NOT NULL, modules INTEGER, theorems INTEGER, skipped INTEGER
);
CREATE TABLE IF NOT EXISTS proof_sites (
    project TEXT, module TEXT, owner TEXT, node INTEGER, site INTEGER, goal_key TEXT,
    head TEXT, via TEXT, recipe TEXT, evidence TEXT, needs TEXT, term TEXT, goal TEXT,
    PRIMARY KEY (project, module, owner, site)
) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS by_shape ON proof_sites(goal_key,project,recipe);
CREATE INDEX IF NOT EXISTS by_owner ON proof_sites(project,owner);
"""


def ingest(db: sqlite3.Connection, project: str, revision: str, streams: Iterable[Iterable[str]]) -> dict:
    """Atomically replace a single project's snapshot. Refuse overlapping shards."""
    if not project.strip() or not revision.strip():
        raise ValueError("project and revision required")
    db.executescript(SCHEMA)
    modules: set[str] = set()
    theorems = indexed = skipped = 0
    with db:
        db.execute("DELETE FROM proof_sites WHERE project=?", (project,))
        previous = None
        for stream in streams:
            for module, owner, g, typ, value in parse(stream):
                if g is not previous:
                    if module in modules:
                        raise ValueError(f"duplicate module {module}")
                    modules.add(module)
                    previous = g
                theorems += 1
                # Site 0 represents the entire statement. Positive sites are local bindings.
                for site, (node, ctx, target, proof) in enumerate(_sites(g, typ, value)):
                    if site and head(g, target) not in PREDICATES:
                        skipped += 1
                        continue
                    try:
                        r = describe(g, ctx, target, proof)
                    except Skip:
                        skipped += 1
                        continue
                    db.execute("INSERT INTO proof_sites VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)", (
                        project, module, owner, node, site, r["key"], r["head"], r["via"],
                        r["recipe"], pack(r["facts"]), pack(r["needs"]),
                        pack(r["term"]) if r["term"] else None, pack(r["goal"])))
                    indexed += 1
        if not theorems or not indexed:
            raise ValueError("no indexable proof sites")
        db.execute("INSERT OR REPLACE INTO proof_sources VALUES(?,?,?,?,?)",
                   (project, revision, len(modules), theorems, skipped))
    return dict(project=project, revision=revision, modules=len(modules), theorems=theorems,
                indexed=indexed, skipped=skipped)


def _sites(g: Graph, typ: int, value: int):
    yield value, (), typ, value
    yield from bindings(g, value)


def donors(db: sqlite3.Connection, project: str, owner: str, *, site: int | None = None,
           soft: bool = False, limit: int = 5) -> list[dict]:
    """Leave the entire target project out. Group identical recipes before counting support."""
    rows = db.execute("""
        SELECT t.module, t.site, t.goal_key, t.via, t.evidence, t.recipe,
               d.project, s.revision, d.module, d.owner, d.site, d.via, d.recipe,
               d.needs, d.term, d.evidence
        FROM proof_sites t JOIN proof_sites d ON t.goal_key=d.goal_key AND t.goal=d.goal
        JOIN proof_sources s ON s.project=d.project
        WHERE t.project=? AND t.owner=? AND (? IS NULL OR t.site=?)
          AND t.project<>d.project AND d.recipe IS NOT NULL
        ORDER BY t.module,t.site,d.recipe,d.project,d.module,d.owner,d.site
    """, (project, owner, site, site))
    matches: dict[tuple, dict] = {}
    support: dict[tuple, set] = {}
    for (module, index, shape, original, have, current, other, rev, source, theorem, pos,
         via, recipe, needs, term, evidence) in rows:
        k = (module, index, recipe)
        if k not in support:
            support[k] = set()
            available, required = json.loads(have), json.loads(evidence)
            premises = [required[f] for f in json.loads(needs)]
            missing = [i for i, f in enumerate(json.loads(needs)) if available.get(f) != required[f]]
            if missing and not soft:
                continue
            matches[k] = dict(project=project, module=module, owner=owner, site=index,
                              goal_key=shape, original=original, via=via, recipe=recipe,
                              donor=other, revision=rev, source_module=source, source_owner=theorem,
                              source_site=pos, same_term=current == recipe, missing=missing,
                              premises=premises, term=json.loads(term), verified=False)
        support[k].add((other, source))
    for k, r in matches.items():
        r["modules"] = len(support[k])
    return sorted(matches.values(), key=lambda r: (
        len(r["missing"]), -r["modules"], len(r["term"]), r["site"], r["recipe"]))[:limit]


def sites(db: sqlite3.Connection, project: str, owner: str | None, goal: str | None, limit: int) -> list:
    rows = db.execute("""
        SELECT s.module, s.owner, s.site, s.goal_key, s.head, s.via, s.recipe, p.revision
        FROM proof_sites s JOIN proof_sources p USING(project)
        WHERE s.project=? AND (? IS NULL OR s.owner=?) AND (? IS NULL OR s.goal_key=?)
        ORDER BY s.module, s.owner, s.site LIMIT ?
    """, (project, owner, owner, goal, goal, limit))
    return [dict(module=m, owner=o, site=n, goal_key=k, head=h, via=v, recipe=r, revision=rev)
            for m, o, n, k, h, v, r, rev in rows]


def hot(db: sqlite3.Connection, limit: int) -> list[dict]:
    rows = db.execute("""
        SELECT goal_key, head, count(*), count(DISTINCT project), count(DISTINCT recipe)
        FROM proof_sites GROUP BY goal_key, head HAVING count(DISTINCT project)>1
        ORDER BY count(DISTINCT project) DESC, count(*) DESC, goal_key LIMIT ?
    """, (limit,))
    return [dict(goal_key=k, head=h, sites=n, projects=p, recipes=r) for k, h, n, p, r in rows]


def export(root: Path, path: Path, selected: list[str]) -> None:
    sysroot = toolchain_sysroot(root)
    modules = sorted(built_modules(root, dependencies=False), key=lambda m: m.module)
    if selected:
        modules = [m for m in modules if m.module in selected]
        missing = set(selected) - {m.module for m in modules}
        if missing:
            raise ValueError(f"missing built modules: {sorted(missing)}")
    if not modules:
        raise ValueError("build the project before indexing")
    version = _lean_build(sysroot / "lib/lean/Init.olean")
    if any(_lean_build(m.olean) != version for m in modules):
        raise ValueError("stale toolchain, rebuild selected modules")
    manifest = path.with_suffix(".manifest")
    manifest.write_text("\n".join(scan_manifest(modules)) + "\n")
    subprocess.run([scan_binary(sysroot, source="ProofGraph.lean"), manifest, path],
                   env=lean_tool_env(sysroot), check=True)


def shards(paths: list[Path]):
    for path in paths:
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(path, "rt", encoding="utf-8") as f:
            yield f


def main(argv: list[str] | None = None) -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("database", type=Path)
    sub = p.add_subparsers(dest="action", required=True)
    for name in ("index", "ingest"):
        cmd = sub.add_parser(name)
        cmd.add_argument("project")
        cmd.add_argument("revision")
        if name == "index":
            cmd.add_argument("checkout", type=Path)
            cmd.add_argument("--module", action="append", default=[])
        else:
            cmd.add_argument("files", nargs="+", type=Path)
    q = sub.add_parser("lookup")
    q.add_argument("project")
    q.add_argument("owner")
    q.add_argument("--site", type=int)
    q.add_argument("--soft", action="store_true", help="include proposals missing premises")
    show = sub.add_parser("sites")
    show.add_argument("project")
    show.add_argument("--owner")
    show.add_argument("--key")
    for cmd in (show, q, sub.add_parser("hot")):
        cmd.add_argument("--limit", type=int, default=5)
    a = p.parse_args(argv)
    if not 1 <= getattr(a, "limit", 5) <= 200:
        p.error("--limit must be 1..200")
    write = a.action in ("index", "ingest")
    url = a.database.resolve().as_uri() + ("?mode=rwc" if write else "?mode=ro")
    with closing(sqlite3.connect(url, uri=True)) as db:
        if a.action == "index":
            with tempfile.TemporaryDirectory(dir=a.database.resolve().parent) as tmp:
                out = Path(tmp) / "graph.tsv"
                export(a.checkout.resolve(), out, a.module)
                result = ingest(db, a.project, a.revision, shards([out]))
        elif a.action == "ingest":
            result = ingest(db, a.project, a.revision, shards(a.files))
        elif a.action == "sites":
            result = sites(db, a.project, a.owner, a.key, a.limit)
        elif a.action == "hot":
            result = hot(db, a.limit)
        else:
            result = donors(db, a.project, a.owner, site=a.site, soft=a.soft, limit=a.limit)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
