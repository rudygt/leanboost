"""Per run: on one daemon per file, the original then each accepted candidate in order: a check, then an
interface. Run once with the reference code (re-elaborates after a proof edit) and once with the fixed code;
`compare` then reports timing, equality and the fidelity verdict of every accepted candidate.

    TAG=ref PYTHONPATH=<ref src> python recheck_interface.py run RUN...
    TAG=fix PYTHONPATH=<fix src> python recheck_interface.py run RUN...
    PYTHONPATH=<fix src> python recheck_interface.py compare RUN...

`PROJECT` names the built formal-papers checkout (default `./formal-papers`). The candidates are sent as
overlays, so the checkout is never written and the runs can go in parallel.
"""
import json, os, subprocess, sys, time
from pathlib import Path

project = Path(os.environ.get("PROJECT", "formal-papers")).resolve()  # the built formal-papers checkout


def run(rundir: Path, tag: str) -> None:
    from leanboost.session import _rpc, ensure_daemon

    sdir = rundir / f"recheck-session-{tag}"
    out = {}
    for log in sorted(rundir.glob("PaperLib*.jsonl")):
        ev = [json.loads(l) for l in log.read_text().splitlines()]
        start = next(e for e in ev if e["event"] == "start")
        work = Path(start["work_file"])
        if not work.is_absolute():  # logs in this repository give paths relative to the project
            work = project / work
        cands = log.with_name(log.stem + ".candidates")
        stop = [sys.executable, "-m", "leanboost.session", "stop", "--root", str(project), "--session-dir", str(sdir)]
        subprocess.run(stop, capture_output=True)
        sock = ensure_daemon(sdir, project)

        def call(op: str, sha: str):
            # An overlay: the candidate's text is checked without writing the file, so runs go in parallel.
            text = (cands / f"{sha}.lean").read_text()
            t = time.perf_counter()
            r = _rpc(sock, {"op": op, "file_path": str(work), "text": text, "timeout": 900}, 930)
            return round(time.perf_counter() - t, 2), r

        try:
            shas = [("baseline", start["baseline_candidate"])] + [
                ("accepted", e["candidate"]) for e in ev if e["event"] == "iteration" and e.get("accepted")]
            for kind, sha in shas:
                tc, c = call("check", sha)
                ti, r = call("interface", sha)
                out[f"{log.stem}/{sha}"] = {"kind": kind, "check_s": tc, "interface_s": ti, "added": r.get("added_cmds"),
                                            "reused": r.get("reused_cmds"), "iface": r}
                print(tag, log.stem.split(".")[-1], kind, tc, ti, r.get("added_cmds"), r.get("ok"), flush=True)
        finally:
            subprocess.run(stop, capture_output=True)
    (rundir / f"recheck_{tag}.json").write_text(json.dumps(out))


def compare(rundir: Path) -> None:
    from leanboost.fidelity import compare_interface

    ref = json.loads((rundir / "recheck_ref.json").read_text())
    fix = json.loads((rundir / "recheck_fix.json").read_text())
    base_of = {k.split("/")[0]: v["iface"] for k, v in ref.items() if v["kind"] == "baseline"}
    same = differ = 0
    for k, v in ref.items():
        if v["kind"] != "accepted":
            continue
        decl = lambda i: sorted(json.dumps(d, sort_keys=True) for d in i.get("declarations") or [])
        if decl(v["iface"]) == decl(fix[k]["iface"]):
            same += 1
        else:
            differ += 1
            print("DIFFERS", k)
        verdict = compare_interface(base_of[k.split("/")[0]], v["iface"])
        if verdict.get("violations"):
            print("VIOLATION", k, [x.get("kind") for x in verdict["violations"]][:5], json.dumps(verdict["violations"])[:400])
    acc = [k for k, v in ref.items() if v["kind"] == "accepted"]
    t = lambda d: round(sum(d[k]["interface_s"] for k in acc), 1)
    print(rundir.name, f"accepted {len(acc)}: interfaces identical {same}, different {differ};",
          f"interface time ref {t(ref)} s, fix {t(fix)} s")


if __name__ == "__main__":
    cmd, runs = sys.argv[1], [Path(a) for a in sys.argv[2:]]
    for r in runs:
        run(r, os.environ["TAG"]) if cmd == "run" else compare(r)
