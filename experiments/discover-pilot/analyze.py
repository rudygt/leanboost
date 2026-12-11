"""Summarize pilot-1: leanboost vs plain lean on the same candidates, the model's time and the LLM spend."""
import json, statistics as st
from pathlib import Path

R = Path(__file__).parent / "pilot-1"
replay = json.loads((R / "replay.json").read_text())["rows"]
pilot = {r["file"].replace("/", ".").removesuffix(".lean"): r for r in json.loads((R / "pilot.json").read_text())["files"]}
ledger = [json.loads(l) for l in (R / "ledger.jsonl").read_text().splitlines()]
plain = {(r["log"].removesuffix(".jsonl"), r["sha"]): r for r in replay}

tot = dict(att=0, acc=0, lb_check=0.0, lb_iface=0.0, lb_base=0.0, pl_cand=0.0, pl_cand_cpu=0.0, pl_base=0.0, pl_base_cpu=0.0,
           model=0.0, tac=0, tok=0, hb=0, lines=0)
print(f"{'file':22} {'acc':>5} {'lb chk med':>10} {'plain med':>9} {'x':>5} {'lb loop cpu':>11} {'plain cpu':>9} {'lb peak':>8} {'plain pk':>8}  simplification")
for log in sorted(R.glob("*.jsonl")):
    if log.name == "ledger.jsonl": continue
    name = log.stem
    ev = [json.loads(l) for l in log.read_text().splitlines()]
    start = next(e for e in ev if e["event"] == "start"); done = next(e for e in ev if e["event"] == "done")
    its = [e for e in ev if e["event"] == "iteration" and e.get("candidate")]
    lb = [e["check_s"] for e in its]; iface = [e.get("interface_s") or 0 for e in its]
    pl = [plain[(name, e["candidate"])] for e in its]; base = plain[(name, start["baseline_candidate"])]
    acc = sum(1 for e in its if e.get("accepted"))
    d = done["diff"]; p = pilot[name]
    plain_cpu = sum(r["cpu_s"] for r in pl) + base["cpu_s"]
    print(f"{name.split('.')[-1][:22]:22} {acc}/{len(its):<3} {st.median(lb):9.1f}s {st.median(r['wall_s'] for r in pl):8.1f}s "
          f"{st.median(r['wall_s'] for r in pl)/st.median(lb):4.1f}x {str(p.get('leanboost_cpu_s'))+'s':>11} {plain_cpu:8.0f}s "
          f"{str(p.get('leanboost_peak_pss_mib')):>8} {max(r['max_rss_mib'] for r in pl):8.0f}  "
          f"{d['delta_tactics']:+d} tac ({d['baseline_tactics']}), {d['delta_tokens']:+d} tok, {d['delta_lines']:+d} lines, {d['delta_heartbeats']/1e6:+.1f}M hb")
    tot["att"] += len(its); tot["acc"] += acc; tot["lb_check"] += sum(lb); tot["lb_iface"] += sum(iface); tot["lb_base"] += start["baseline_s"]
    tot["pl_cand"] += sum(r["wall_s"] for r in pl); tot["pl_cand_cpu"] += sum(r["cpu_s"] for r in pl)
    tot["pl_base"] += base["wall_s"]; tot["pl_base_cpu"] += base["cpu_s"]
    tot["model"] += sum(e.get("proposer_s") or 0 for e in ev if e["event"] == "iteration")
    tot["tac"] += d["delta_tactics"]; tot["tok"] += d["delta_tokens"]; tot["hb"] += d["delta_heartbeats"]; tot["lines"] += d["delta_lines"]
print()
print(json.dumps({k: (round(v, 1) if isinstance(v, float) else v) for k, v in tot.items()}, indent=0))
cpu_known = [p["leanboost_cpu_s"] for p in pilot.values() if p.get("leanboost_cpu_s")]
print("leanboost loop CPU (5 files with data):", round(sum(cpu_known), 1))
spent = sum(r["cost_usd"] for r in ledger)
u = {k: sum((r.get("usage") or {}).get(k, 0) for r in ledger) for k in ("input_tokens", "output_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")}
print("LLM:", len(ledger), "calls, $%.2f" % spent, u, "stops", [r.get("stop_reason") for r in ledger].count("max_tokens"), "max_tokens")
