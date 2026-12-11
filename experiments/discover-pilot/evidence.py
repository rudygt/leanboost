"""Every number in docs/empirical-evidence.md, recomputed from the run folders.

    python3 experiments/discover-pilot/evidence.py experiments/discover-pilot/pilot-{1,2,3}

Per run it reads `ledger.jsonl` (model calls), the discover logs (`<module>.jsonl`), `replay.json`
(plain `lean` on each candidate) and `replay_leanboost.json` (leanboost alone on the same candidates).
"""
from __future__ import annotations

import json
import statistics
import sys
from pathlib import Path


def events(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def run_summary(run: Path) -> dict:
    ledger = [r for r in events(run / "ledger.jsonl") if not r.get("error")]
    logs = sorted(p for p in run.glob("*.jsonl") if p.name != "ledger.jsonl")
    attempts = accepted = declined = unchanged = 0
    net = dict(tactics=0, tokens=0, lines=0, heartbeats=0)
    for log in logs:
        ev = events(log)
        its = [e for e in ev if e["event"] == "iteration"]
        attempts += len(its)
        accepted += sum(1 for e in its if e.get("accepted"))
        declined += sum(1 for e in its if (e.get("reason") or "").startswith("no_proposal"))
        unchanged += sum(1 for e in its if (e.get("reason") or "").startswith("no_change"))
        done = next((e for e in ev if e["event"] == "done"), None)
        if done and done.get("diff"):
            for k in net:
                net[k] += done["diff"][f"delta_{k}"]
    plain = json.loads((run / "replay.json").read_text())
    warm = json.loads((run / "replay_leanboost.json").read_text())
    p_rows, w_rows = plain["rows"], warm["rows"]

    def part(rows: list[dict], kind: str, key: str) -> float:
        return sum(r[key] for r in rows if (r["kind"] == "baseline") == (kind == "baseline"))

    cand_plain = [r for r in p_rows if r["kind"] != "baseline"]
    cand_warm = [r for r in w_rows if r["kind"] != "baseline"]
    return {
        "run": run.name,
        "model": ledger[0]["model"] if ledger else None,
        "effort": ledger[0].get("effort") if ledger else None,
        "calls": len(ledger),
        "spend_usd": round(sum(r["cost_usd"] for r in ledger), 2),
        "model_s": round(sum(r.get("seconds") or 0 for r in ledger)),
        "output_tokens": sum((r.get("usage") or {}).get("output_tokens", 0) for r in ledger),
        "files": len(logs),
        "attempts": attempts,
        "accepted": accepted,
        "declined": declined,
        "unchanged": unchanged,
        "net": net,
        "first_check": {
            "plain_wall_s": round(part(p_rows, "baseline", "wall_s"), 1),
            "plain_cpu_s": round(part(p_rows, "baseline", "cpu_s"), 1),
            "leanboost_wall_s": round(part(w_rows, "baseline", "wall_s"), 1),
            "leanboost_cpu_s": round(part(w_rows, "baseline", "cpu_s"), 1),
        },
        "candidates": {
            "checks": len(cand_plain),
            "plain_wall_s": round(sum(r["wall_s"] for r in cand_plain), 1),
            "plain_cpu_s": round(sum(r["cpu_s"] for r in cand_plain), 1),
            "plain_median_s": round(statistics.median(r["wall_s"] for r in cand_plain), 2) if cand_plain else None,
            "leanboost_wall_s": round(sum(r["wall_s"] for r in cand_warm), 1),
            "leanboost_cpu_s": round(sum(r["cpu_s"] for r in cand_warm), 1),
            "leanboost_median_s": round(statistics.median(r["wall_s"] for r in cand_warm), 2) if cand_warm else None,
        },
        "peak_memory_mib": {
            "plain": plain["summary"]["plain_peak_rss_mib"],
            "leanboost": warm["summary"]["peak_pss_mib"],
        },
        "verdict_disagreements": len(plain["summary"]["verdict_disagreements"]),
    }


def main(argv: list[str]) -> int:
    runs = [run_summary(Path(a)) for a in argv[1:]]
    print(json.dumps(runs, indent=2))
    total = {k: sum(r["candidates"][k] for r in runs) for k in ("checks", "plain_wall_s", "plain_cpu_s", "leanboost_wall_s", "leanboost_cpu_s")}
    first = {k: sum(r["first_check"][k] for r in runs) for k in runs[0]["first_check"]} if runs else {}
    print(json.dumps({"all_runs_candidates": total, "all_runs_first_check": first}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
