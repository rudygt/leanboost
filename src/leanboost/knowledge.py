"""Experimental, opt-in feedback for the proof directory. No proof text or transcripts."""
from __future__ import annotations

import argparse
import dataclasses
import json
import re
import sqlite3
from collections.abc import Callable
from contextlib import closing
from pathlib import Path

from .directory import donors

SCHEMA = """
CREATE TABLE IF NOT EXISTS proof_trials (
    trial TEXT PRIMARY KEY, project TEXT NOT NULL, revision TEXT NOT NULL, owner TEXT NOT NULL,
    site INTEGER NOT NULL, goal_key TEXT NOT NULL, recipe TEXT NOT NULL,
    outcome TEXT NOT NULL CHECK(outcome IN ('verified','rejected','reverted')),
    tokens_saved INTEGER, heartbeats_saved INTEGER, elapsed_ms INTEGER CHECK(elapsed_ms>=0)
)
"""
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]{0,159}")


def record(db: sqlite3.Connection, *, trial: str, project: str, revision: str, owner: str,
           site: int, goal_key: str, recipe: str, outcome: str, tokens_saved: int | None = None,
           heartbeats_saved: int | None = None, elapsed_ms: int | None = None) -> None:
    """Explicit assessment of an attempted recipe, independent of merely displaying a hint."""
    if not trial.strip() or outcome not in ("verified", "rejected", "reverted"):
        raise ValueError("trial ID and a final outcome required")
    if outcome != "verified" and (tokens_saved is not None or heartbeats_saved is not None):
        raise ValueError("only a verified edit can receive savings")
    with db:
        db.execute(SCHEMA)
        db.execute("CREATE INDEX IF NOT EXISTS proof_feedback ON proof_trials(goal_key,recipe,project)")
        db.execute("BEGIN IMMEDIATE")
        row = db.execute("""
            SELECT 1 FROM proof_sites t JOIN proof_sources s ON s.project=t.project
            JOIN proof_sites d ON d.goal_key=t.goal_key AND d.goal=t.goal AND d.project<>t.project
            WHERE t.project=? AND s.revision=? AND t.owner=? AND t.site=?
              AND t.goal_key=? AND d.recipe=? AND t.recipe IS NOT d.recipe
        """, (project, revision, owner, site, goal_key, recipe)).fetchone()
        if not row:
            raise ValueError("stale site or unknown alternative")
        db.execute("INSERT INTO proof_trials VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                   (trial, project, revision, owner, site, goal_key, recipe, outcome,
                    tokens_saved, heartbeats_saved, elapsed_ms))


def suggest(db: sqlite3.Connection, project: str, owner: str, revision: str) -> dict | None:
    """Only show a different, simple constant name. Keep the target project out of all votes."""
    if db.execute("SELECT 1 FROM proof_sources WHERE project=? AND revision=?",
                  (project, revision)).fetchone() is None:
        raise ValueError("project revision does not match the proof directory")
    has_trials = db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='proof_trials'").fetchone()
    options = []
    for r in donors(db, project, owner, limit=200):
        if r["via"] == r["original"] or not NAME.fullmatch(r["via"]) or r["via"] == owner:
            continue
        won = tried = 0
        if has_trials:
            won, tried = db.execute("""
                SELECT count(*) FILTER(WHERE outcome='verified'),count(*) FROM proof_trials
                WHERE goal_key=? AND recipe=? AND project<>?
            """, (r["goal_key"], r["recipe"], project)).fetchone()
        options.append(dict(site=r["site"], goal_key=r["goal_key"], recipe=r["recipe"],
                            via=r["via"], premises=len(r["premises"]), modules=r["modules"],
                            successes=won, attempts=tried))
    return max(options, key=lambda x: ((x["successes"]+1)/(x["attempts"]+2), x["modules"]), default=None)


def guide(proposer: Callable, database: Path, project: str, revision: str, emit: Callable) -> Callable:
    """Wrap an external proposer. No graph hints for retries or declarations we have already edited."""
    url = database.resolve().as_uri() + "?mode=ro"
    seen = set()

    def propose(ctx):
        if ctx.target_decl in seen or ctx.attempt != 1:
            return proposer(ctx)
        seen.add(ctx.target_decl)
        with closing(sqlite3.connect(url, uri=True)) as db:
            hint = suggest(db, project, ctx.target_decl, revision)
        if hint:
            emit(dict(event="hint", target=ctx.target_decl, project=project, revision=revision, **hint))
            note = (f"\nOptional unverified lead from another project: try {hint['via']} "
                    f"at a matching subgoal ({hint['premises']} local premises). "
                    "Check availability and fit in Lean. Skip it if irrelevant.")
            ctx = dataclasses.replace(ctx, prompt=ctx.prompt + note)
        return proposer(ctx)
    return propose


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("database", type=Path)
    p.add_argument("project")
    p.add_argument("revision")
    p.add_argument("owner")
    p.add_argument("--record", metavar="JSON", help="explicit final assessment of a tried recipe")
    a = p.parse_args()
    mode = "rw" if a.record else "ro"
    with closing(sqlite3.connect(a.database.resolve().as_uri() + "?mode=" + mode, uri=True)) as db:
        if a.record:
            record(db, project=a.project, revision=a.revision, owner=a.owner, **json.loads(a.record))
        print(json.dumps(suggest(db, a.project, a.owner, a.revision)))


if __name__ == "__main__":
    main()
