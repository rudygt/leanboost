"""Paired whole-file checks of proof attempts on a pinned, small DEFLATE slice."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import time

from leanboost import Client
from leanboost.toolchain import toolchain_sysroot

# Inclusive, one-based tactic lines following := by. Source hashes guard the ranges.
SPANS = {
    "Huffman": [(39, 41), (63, 68)],
    "HuffmanKraft": [(47, 54), (192, 195), (348, 355)],
    "HuffmanEncode": [(237, 239), (1021, 1023), (2027, 2051)],
}
PINS = {
    "Zip/Spec/Huffman.lean": "b7bfdbaf277841b8924e51ddb59e9d00803697a81c7e1a90f9f28b932c3d59fd",
    "Zip/Spec/HuffmanKraft.lean": "bb21f856304ec6290baa8357592b37eafd12131db4c2ba3a11365f0c73826d91",
    "Zip/Spec/HuffmanEncode.lean": "a6bd7aa484f63582534b51c2ba076c351af1a5d938ad04e3d1412b04841ba591",
    "ZipForStd/Array.lean": "545d5df9d2fc909dc66f36968e350e90ac3d54ee8d7094887536d2f0f7827bf5",
    "ZipForStd/List.lean": "c51d38e4e04f47d66ed98ded10ea72463669138fb741d0408d602edecea0f2ac",
}


def prepare(root, zip_dir, common):
    for name, digest in PINS.items():
        data = ((common if name.startswith("ZipForStd/") else zip_dir) / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"source differs from pinned input: {name}")
        (root / name).parent.mkdir(exist_ok=True, parents=True)
        (root / name).write_bytes(data)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n")
    (root / "lakefile.toml").write_text(
        'name = "replay"\n[[lean_lib]]\nname = "Zip"\n[[lean_lib]]\nname = "ZipForStd"\n')
    sysroot = toolchain_sysroot(root)
    subprocess.run([sysroot / "bin/lake", "build", "Zip.Spec.Huffman", "ZipForStd.Array"],
                   cwd=root, check=True, stdout=subprocess.DEVNULL)
    return sysroot


def cases(source, spans):
    yield 0, "initial", source
    lines = source.splitlines(keepends=True)
    for start, stop in spans:
        if not lines[start - 2].rstrip().endswith(":= by") or lines[stop].strip():
            raise ValueError(f"bad span at {start}")
        for tactic in ["rfl", "assumption", "simp"]:
            yield start, tactic, "".join(lines[:start-1] + ["  " + tactic + "\n"] + lines[stop:])
        yield start, "restore", source


def replay(root, sysroot, module, trial, stream):
    source = (root / "Zip/Spec" / (module + ".lean")).read_text()
    path = root / "Replay.lean"
    env = dict(os.environ, LEAN_PATH=str(root / ".lake/build/lib/lean"))
    begin = time.perf_counter()
    with Client(project=root, max_open=1) as client:
        setup = time.perf_counter() - begin
        for i, (line, tactic, text) in enumerate(cases(source, SPANS[module])):
            path.write_text(text)
            order = ["plain", "boost"]
            if (trial + i) % 2:
                order.reverse()
            row = dict(module=module, trial=trial, line=line, tactic=tactic, first=order[0],
                       sha256=hashlib.sha256(text.encode()).hexdigest(), setup=setup if not i else 0)
            for method in order:
                start = time.perf_counter()
                if method == "plain":
                    p = subprocess.run([sysroot / "bin/lean", path.name], cwd=root, env=env,
                                       capture_output=True, timeout=180)
                    if p.returncode and (p.returncode != 1 or b"error:" not in p.stdout + p.stderr):
                        raise RuntimeError((p.stdout + p.stderr)[-600:])
                    row["plain_ok"] = p.returncode == 0
                else:
                    check = client.check(path, timeout=180)
                    row["boost_ok"] = check.ok
                    row["reused"] = check.reused_cmds
                    if not check.ok and not check.errors:
                        raise RuntimeError(check.hint or "no Lean diagnostics")
                row[method] = time.perf_counter() - start
            if i == 4 * len(SPANS[module]):
                start = time.perf_counter()
                client.close()
                row["close"] = time.perf_counter() - start
            if not check.ok:
                plain_lines = sorted({int(x) for x in re.findall(rb"Replay.lean:(\d+):\d+: error:", p.stdout + p.stderr)})
                row["error_lines"] = sorted({d.line for d in check.errors})
                if not plain_lines or plain_lines != row["error_lines"]:
                    raise RuntimeError((row, plain_lines, p.stdout[:300]))
            print(json.dumps(row), file=stream, flush=True)
            if row["plain_ok"] != row["boost_ok"] or (tactic in {"initial", "restore"} and not check.ok):
                raise RuntimeError((row, p.stdout[-500:], check.errors[:2]))
            print(module, trial, line, tactic, check.ok, round(row["plain"], 3), round(row["boost"], 3), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip", type=Path)
    parser.add_argument("common", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--trials", type=int, default=2)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("at least one trial required")
    with tempfile.TemporaryDirectory(dir=args.output.resolve().parent) as tmp:
        root = Path(tmp)
        sysroot = prepare(root, args.zip, args.common)
        with args.output.open("x") as stream:
            for t in range(args.trials):
                for name in (list(SPANS) if t % 2 == 0 else list(reversed(SPANS))):
                    replay(root, sysroot, name, t, stream)


if __name__ == "__main__":
    main()
