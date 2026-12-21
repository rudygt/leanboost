"""The `.olean` pack: workers load dependencies from it, and a rebuilt module from its own files."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from leanboost import Client, pack
from leanboost.pack import build_pack, find_pack, pack_path
from leanboost.toolchain import find_lean_sysroot, prepend_library_path


@unittest.skipUnless(sys.platform.startswith("linux"), "packs work on Linux only")
class TestPack(unittest.TestCase):
    """A project with one dependency, `Dep`: a `module` (five files) that imports a plain one (three files).

    Only the dependency is packed, not the toolchain (2 GB), so these workers load from the pack and from files."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.sysroot = find_lean_sysroot()

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root, self.dep = self.base / "proj", self.base / "dep"
        self.lib = self.dep / ".lake" / "build" / "lib" / "lean"
        (self.lib / "Dep").mkdir(parents=True)
        (self.root / ".lake").mkdir(parents=True)
        version = self.sysroot.name.rsplit("---", 1)[-1]
        (self.root / "lean-toolchain").write_text(f"leanprover/lean4:{version}\n")
        (self.root / "lakefile.toml").write_text('name = "proj"\n[[lean_lib]]\nname = "Proj"\n')
        (self.root / "lake-manifest.json").write_text(json.dumps(
            {"version": "1.1.0", "packagesDir": ".lake/packages", "name": "proj",
             "packages": [{"type": "path", "name": "dep", "dir": "../dep", "inherited": False}]}))
        self.compile("Dep/Plain", "def plain : Nat := 123456789012345678901234567890\n"
                                  "theorem plain_pos : 0 < plain := by decide\n")
        self.compile("Dep/Mod", self.mod(41))
        toolchain = str(self.sysroot / "lib" / "lean")
        real = pack._packed_dirs
        for p in (patch.object(pack, "CACHE_ROOT", self.base / "cache"),
                  patch.object(pack, "_packed_dirs", lambda *a: [d for d in real(*a) if d != os.path.realpath(toolchain)]),
                  patch.dict(os.environ, {"LEAN_SYSROOT": str(self.sysroot), "LEANBOOST_ENGINE": "local"})):
            p.start()
            self.addCleanup(p.stop)
        os.environ.pop("LEANBOOST_NO_PACK", None)

    @staticmethod
    def mod(n: int) -> str:
        return (f"module\npublic section\n/-- The answer, almost. -/\n@[expose] def modValue : Nat := {n}\n"
                f"@[simp] theorem modValue_eq : modValue = {n} := rfl\ntheorem hidden : 1 + 1 = 2 := by simp\n")

    def compile(self, name: str, source: str) -> None:
        """What Lake does for a module: Lean writes new files and moves them into place."""
        src = self.dep / f"{name}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source)
        env = {**os.environ, "LEAN_PATH": f"{self.lib}:{self.sysroot / 'lib' / 'lean'}"}
        prepend_library_path(env, str(self.sysroot / "lib" / "lean"))
        subprocess.run([str(self.sysroot / "bin" / "lean"), "-o", str(self.lib / f"{name}.olean"), str(src)],
                       cwd=self.dep, env=env, check=True)

    def run_check(self, text: str, **env: str) -> tuple[bool, list[str], int]:
        with patch.dict(os.environ, env), Client(self.root) as lean:
            r = lean.check("F.lean", text=text)
            worker = lean._pool._pool.workers()[0][1]
            maps = Path(f"/proc/{worker.pid}/maps").read_text()
            self.assertEqual(bool(worker.ready_info["pack_files"]), ".pack" in maps)
            return r.ok, [d.message for d in r.diagnostics], worker.ready_info["pack_files"]

    TEXT = ("import Dep.Plain\nimport Dep.Mod\n#eval plain + modValue\n#print axioms plain_pos\n"
            "example : modValue = 41 := by simp\nexample : modValue = 42 := by simp\n")

    def test_a_check_is_the_same_with_and_without_the_pack(self) -> None:
        plain = self.run_check(self.TEXT)
        self.assertEqual(plain[2], 0)
        path, files, size, left_out = build_pack(self.root)
        on_disk = [p for p in self.lib.rglob("*") if ".olean" in p.name or p.suffix in (".ir", ".sig")]
        self.assertEqual((files, left_out), (len(on_disk), []))
        self.assertEqual(path.stat().st_size, size)
        packed = self.run_check(self.TEXT)
        self.assertGreaterEqual(packed[2], 4)  # the plain module's .olean, the other's three
        self.assertEqual(packed[:2], plain[:2])
        self.assertIn("123456789012345678901234567931", packed[1][0])  # a big number: relocated limbs
        self.assertFalse(packed[0])  # the last example is false
        self.assertEqual(self.run_check(self.TEXT, LEANBOOST_NO_PACK="1"), plain)

    def test_a_rebuilt_module_is_loaded_from_its_own_files(self) -> None:
        build_pack(self.root)
        before = self.run_check("import Dep.Plain\nimport Dep.Mod\nexample : modValue = 41 := by simp\n")
        self.assertTrue(before[0])
        time.sleep(0.01)
        self.compile("Dep/Mod", self.mod(42))
        after = self.run_check("import Dep.Plain\nimport Dep.Mod\nexample : modValue = 42 := by simp\n")
        self.assertTrue(after[0], after)
        self.assertGreater(after[2], 0)  # the other module still comes from the pack
        self.assertLess(after[2], before[2])

    def test_a_module_with_one_changed_file_is_not_read_from_the_pack(self) -> None:
        # Its files point into each other: they must all come from one place.
        build_pack(self.root)
        whole = self.run_check("import Dep.Mod\nexample : modValue = 41 := by simp\n")
        private = self.lib / "Dep" / "Mod.olean.private"
        data = private.read_bytes()
        private.unlink()
        private.write_bytes(data)  # the same bytes in a new file
        part = self.run_check("import Dep.Mod\nexample : modValue = 41 := by simp\n")
        self.assertTrue(whole[0] and part[0])
        self.assertGreater(whole[2], part[2])

    def test_a_damaged_pack_is_ignored(self) -> None:
        path, *_ = build_pack(self.root)
        with path.open("r+b") as f:
            f.truncate(path.stat().st_size - 4096)
        ok, _, files = self.run_check("import Dep.Mod\nexample : modValue = 41 := by simp\n")
        self.assertEqual((ok, files), (True, 0))

    def test_a_file_the_tool_does_not_understand_is_left_out(self) -> None:
        olean = self.lib / "Dep" / "Plain.olean"
        data = bytearray(olean.read_bytes())
        data[5] = 99  # the format version
        olean.unlink()
        olean.write_bytes(data)
        _, files, _, left_out = build_pack(self.root)
        self.assertEqual(len(left_out), 1)
        self.assertIn("Plain.olean (unknown format version)", left_out[0])
        self.assertGreaterEqual(files, 3)
        self.assertTrue(self.run_check("import Dep.Mod\nexample : modValue = 41 := by simp\n")[0])

    def test_the_projects_own_modules_are_not_packed(self) -> None:
        own = self.root / ".lake" / "build" / "lib" / "lean"
        with_own = (str(own), str(self.lib))
        self.assertEqual(pack_path(self.sysroot, with_own, self.root), pack_path(self.sysroot, (str(self.lib),), self.root))
        self.assertIsNone(find_pack(self.sysroot, with_own, self.root))
        self.assertNotIn(os.path.realpath(own), pack._packed_dirs(self.sysroot, with_own, self.root))


if __name__ == "__main__":
    unittest.main()
