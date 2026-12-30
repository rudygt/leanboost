"""The lemma catalog and `leanboost-lemmas`: index built `.olean` files, find a statement by its key."""

from __future__ import annotations

import io
import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost import lemmas
from leanboost.__main__ import main as leanboost
from leanboost.catalog import Catalog, CatalogRow, ModuleFile
from leanboost.toolchain import find_lean_sysroot, lean_version


def row(module, name, key, pkg="Dep", kind="user"):
    return CatalogRow(module, name, key, pkg, kind, True)


class TestCatalog(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-catalog-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.catalog = Catalog(self.tmp / "c.sqlite", home_package="Home")
        self.addCleanup(self.catalog.close)

    def built(self, module, pkg="Dep", body=b"x"):
        path = self.tmp / f"{module}.olean"
        path.write_bytes(body)
        return ModuleFile(module, pkg, path)

    def test_a_module_holds_exactly_its_last_scan(self) -> None:
        a = self.built("A")
        self.catalog.replace_modules([a], [row("A", "old", "k1"), row("A", "kept", "k2")])
        self.catalog.replace_modules([a], [row("A", "kept", "k2")])
        self.assertEqual(self.catalog.by_keys(["k1"]), [])  # renamed or deleted: no longer answers
        self.assertEqual([r["decl_name"] for r in self.catalog.by_keys(["k2"])], ["kept"])
        with self.assertRaises(ValueError):
            self.catalog.replace_modules([a], [row("B", "elsewhere", "k3")])
        self.assertEqual(self.catalog.counts(), {"modules": 1, "theorems": 1})  # the failed replace rolled back

    def test_only_rebuilt_or_new_modules_are_stale(self) -> None:
        a, b = self.built("A"), self.built("B")
        self.catalog.replace_modules([a, b], [])
        self.assertEqual(self.catalog.stale([a, b]), [])
        b = self.built("B", body=b"rebuilt")
        c = self.built("C")
        self.assertEqual([m.module for m in self.catalog.stale([a, b, c])], ["B", "C"])

    def test_dependencies_come_before_the_home_package_and_usable_names_first(self) -> None:
        mods = [self.built("H", "Home"), self.built("D")]
        self.catalog.replace_modules(mods, [
            row("H", "Home.a", "k", "Home"),
            row("D", "Dep.internal", "k", kind="aux"),
            row("D", "Dep.a_longer_name", "k"),
        ])
        names = [r["decl_name"] for r in self.catalog.by_keys(["k"])]
        self.assertEqual(names, ["Dep.a_longer_name", "Dep.internal", "Home.a"])

    def test_a_catalog_without_algebra_keys_is_scanned_again(self) -> None:
        a, b = self.built("A"), self.built("B")
        self.catalog.replace_modules([a, b], [CatalogRow("A", "t", "k", "Dep", "user", True, 7, 9)])
        self.assertEqual([r["decl_name"] for r in self.catalog.by_algebra_key(7)], ["t"])
        self.assertEqual([r["decl_name"] for r in self.catalog.by_general_keys([5, 9])], ["t"])
        self.assertEqual(self.catalog.stale([a, b]), [])
        # As a leanboost with other algebra keys, or with none, left it.
        self.catalog._conn.execute("PRAGMA user_version = 0")
        self.assertFalse(self.catalog.has_algebra_keys())
        self.assertEqual(self.catalog.stale([a, b]), [a, b])
        self.catalog.replace_modules([b], [CatalogRow("B", "u", "k", "Dep", "user", True, 8)])  # `index --own`
        # An old key means nothing now.
        self.assertEqual(self.catalog.by_algebra_key(7) + self.catalog.by_general_keys([9]), [])
        self.assertEqual([r["decl_name"] for r in self.catalog.by_keys(["k"])], ["t", "u"])
        self.assertEqual(self.catalog.stale([a, b]), [a])  # still to be scanned

    def test_a_catalog_from_before_algebra_keys_opens(self) -> None:
        path = self.tmp / "old.sqlite"
        old = sqlite3.connect(path)
        old.executescript("""
            CREATE TABLE modules (module TEXT PRIMARY KEY, package TEXT NOT NULL, olean TEXT NOT NULL,
                mtime_ns INTEGER NOT NULL, size INTEGER NOT NULL, scanned_at REAL NOT NULL) WITHOUT ROWID;
            CREATE TABLE catalog (module TEXT NOT NULL, decl_name TEXT NOT NULL, norm_key TEXT NOT NULL,
                source_pkg TEXT NOT NULL, kind TEXT NOT NULL, exported INTEGER NOT NULL,
                PRIMARY KEY (module, decl_name)) WITHOUT ROWID;
            INSERT INTO catalog VALUES ('A', 't', 'k', 'Dep', 'user', 1);""")
        old.commit()
        old.close()
        shared = Catalog(path, read_only=True)  # another checkout's: searched as it is
        self.assertEqual(([r["decl_name"] for r in shared.by_keys(["k"])], shared.has_algebra_keys()), (["t"], False))
        shared.close()
        opened = Catalog(path)
        self.addCleanup(opened.close)
        self.assertEqual([r["decl_name"] for r in opened.by_keys(["k"])], ["t"])
        self.assertEqual(opened.by_algebra_key(7), [])

    def test_name_search_takes_the_text_literally(self) -> None:
        self.catalog.replace_modules([self.built("A")], [row("A", "add_comm", "k1"), row("A", "addXcomm", "k2")])
        self.assertEqual([r["decl_name"] for r in self.catalog.by_name("d_c")], ["add_comm"])
        self.assertEqual(self.catalog.by_name("ADD_COMM")[0]["total"], 1)


class TestLookupDefaultImports(unittest.TestCase):
    """With no `--import` or `--file`, a statement elaborates against Mathlib when the checkout depends on it."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-lookup-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "proj"
        (self.root / ".lake").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
        (self.tmp / "x.olean").write_bytes(b"x")
        catalog = lemmas.open_catalog(self.root)  # `lookup` refuses an empty one before it elaborates
        catalog.replace_modules([ModuleFile("Dep.Basic", "Dep", self.tmp / "x.olean")], [row("Dep.Basic", "t", "k")])
        catalog.close()

    def default_imports(self, packages_dir: str, *packages: dict[str, Any]) -> tuple[str, ...]:
        """What `lookup` has the daemon elaborate against, under a manifest as Lake writes it (version 1.2.0)."""
        common = {"scope": "", "manifestFile": "lake-manifest.json", "inherited": False, "configFile": "lakefile.lean"}
        (self.root / "lake-manifest.json").write_text(json.dumps({
            "version": "1.2.0", "packagesDir": packages_dir, "packages": [{**common, **p} for p in packages],
            "name": "proj", "lakeDir": ".lake", "fixedToolchain": False}))
        asked: list[tuple[str, ...]] = []

        def key(checkout: Path, statement: str, imports: tuple[str, ...], opens: tuple[str, ...], **_: Any) -> dict:
            asked.append(imports)
            return {"ok": True, "norm_key": "k"}

        with patch.object(lemmas, "statement_key", key), redirect_stdout(io.StringIO()):
            lemmas.main(["lookup", "(x : Nat) : x = x", "--checkout", str(self.root)])
        return asked[0]

    def test_mathlib_under_the_manifests_packages_directory(self) -> None:
        (self.root / "vendor/.lake/packages/mathlib").mkdir(parents=True)
        mathlib = {"type": "git", "name": "mathlib", "url": "https://example.invalid/mathlib4", "subDir": None,
                   "rev": "0" * 40, "inputRev": "main"}
        self.assertEqual(self.default_imports("vendor/.lake/packages", mathlib), ("Mathlib",))

    def test_mathlib_as_a_path_dependency(self) -> None:
        (self.tmp / "mathlib4").mkdir()
        mathlib = {"type": "path", "name": "mathlib", "dir": "../mathlib4"}
        self.assertEqual(self.default_imports(".lake/packages", mathlib), ("Mathlib",))

    def test_init_when_the_checkout_has_no_mathlib(self) -> None:
        self.assertEqual(self.default_imports(".lake/packages"), ("Init",))

    def test_unified_lookup_returns_the_same_matches_and_exit_status(self) -> None:
        for name in ("t", "missing"):
            args = ["lookup", "--name", name, "--checkout", str(self.root), "--json"]
            with redirect_stdout(io.StringIO()) as expected:
                status = lemmas.main(args)
            with redirect_stdout(io.StringIO()) as actual:
                self.assertEqual(leanboost(args), status)
            self.assertEqual(actual.getvalue(), expected.getvalue())


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001 - any failure to locate Lean means skip
        return False
    return True


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestWithLean(unittest.TestCase):
    """A two-module Lake package: index it with the toolchain's library, then look statements up."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-lemmas-"))
        root = cls.root = cls.tmp / "demo"
        (root / "Demo").mkdir(parents=True)
        sysroot = find_lean_sysroot()
        (root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(sysroot)}\n")
        (root / "lakefile.toml").write_text('name = "demo"\ndefaultTargets = ["Demo"]\n\n[[lean_lib]]\nname = "Demo"\n')
        (root / "Demo.lean").write_text("import Demo.Basic\n")
        (root / "Demo" / "Basic.lean").write_text(
            "theorem Demo.swap_add (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
            "theorem Demo.fresh (n : Nat) : n + 0 + 0 = n := rfl\n"
            "theorem Demo.bound (a b : Int) (h : a ≤ b) (_ : 0 < a) : 2 * a ≤ b + a := by omega\n"
            "theorem Demo.general {R : Type} [LE R] [Add R] (f : R → R) (h : ∀ x, f x ≤ x + x) (a : R) :\n"
            "    f a ≤ a + a := h a\n"
            "theorem Demo.nested {R : Type} [LE R] (p : R → Prop) (h : (∀ x : R, x ≤ x) → ∀ x, p x)\n"
            "    (k : ∀ x : R, x ≤ x) (a : R) : p a := h k a\n"
            "def Demo.order (n : Nat) : Nat := n\n"
            "theorem Demo.order_le (a b : Nat) (h : a ≤ b) : Demo.order a ≤ Demo.order b := h\n"
            "theorem Demo.step (f : Nat → Nat) (h : ∀ n, f (n + 1) = f n + 2) (m : Nat) : f (m + 1) = f m + 2 := h m\n"
        )
        env = dict(os.environ, PATH=f"{sysroot / 'bin'}:{os.environ['PATH']}",
                   LEANBOOST_SESSION_DIR=str(cls.tmp / "session"))
        cls.env = env
        subprocess.run(["lake", "build"], cwd=root, env=env, check=True, capture_output=True)

    @classmethod
    def tearDownClass(cls) -> None:
        subprocess.run([sys.executable, "-m", "leanboost.session", "stop", "--root", str(cls.root)],
                       env=cls.env, capture_output=True, check=False)
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def lemmas(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        old = dict(os.environ)
        os.environ.update(self.env)
        try:
            with redirect_stdout(out):
                rc = lemmas.main([*args, "--checkout", str(self.root)])
        finally:
            os.environ.clear()
            os.environ.update(old)
        return rc, out.getvalue()

    def test_index_then_lookup_by_statement_name_and_duplicates(self) -> None:
        rc, out = self.lemmas("index", "--json")
        report = json.loads(out)
        self.assertEqual(rc, 0)
        self.assertGreater(report["theorems"], 1000)  # the toolchain's Init, Std and Lean are in
        rc, out = self.lemmas("index", "--json")
        self.assertEqual(json.loads(out)["scanned"], 0)  # nothing rebuilt: nothing rescanned

        rc, out = self.lemmas("lookup", "(x y : Nat) : x + y = y + x", "--import", "Init", "--json")
        found = {(m["source_pkg"], m["decl_name"]) for m in json.loads(out)["matches"]}
        self.assertEqual(rc, 0)
        self.assertIn(("lean4", "Nat.add_comm"), found)
        self.assertIn(("demo", "Demo.swap_add"), found)

        rc, out = self.lemmas("lookup", "(m : Nat) : m * 7 = 7 * m + 0 + 0 + 0", "--import", "Init")
        self.assertEqual(rc, 1, out)

        rc, out = self.lemmas("lookup", "--name", "swap_add")
        self.assertIn("demo\tDemo.swap_add\tDemo.Basic", out)

        rc, out = self.lemmas("dups", "Demo.Basic")
        self.assertEqual(rc, 1)
        self.assertIn("Demo.swap_add\tDemo.Basic\n", out)
        self.assertIn("= lean4\tNat.add_comm", out)
        self.assertNotIn("Demo.fresh", out)

        rc, out = self.lemmas("dups", "Demo.Unbuilt")
        self.assertEqual(rc, 2)  # not "0 theorems restate one": nothing of it was looked at
        self.assertIn("Demo.Unbuilt not in the index", out)

    def algebraic(self, statement: str, *args: str) -> tuple[int, dict[str, Any]]:
        rc, out = self.lemmas("lookup", "--algebraic", statement, "--json", *args)
        return rc, json.loads(out)

    def test_lookup_up_to_algebra_says_how_the_theorem_proves_the_statement(self) -> None:
        self.lemmas("index")
        demo = ("--import", "Demo.Basic")
        for statement, theorem in [
            ("(y x : Int) (k : 0 < x) : x ≤ y → x + x ≤ x + y", "Demo.bound"),
            ("(x y : Int) : x > 0 → ¬ y < x → 0 ≤ y - x", "Demo.bound"),
            ("(m : Nat) (g : Nat → Nat) (h : ∀ k, g (1 + k) = 2 + g k) : g (1 + m) = 2 + g m", "Demo.step"),
            # A lemma about every type with these operations, for one of them.
            ("(b : Int) (g : Int → Int) (k : ∀ y, y + y ≥ g y) : g b ≤ 2 * b", "Demo.general"),
            # Here `∀ x : R, x ≤ x` depends on `R` in the lemma, and on nothing in its case.
            ("(q : Int → Prop) (k : ∀ y : Int, y ≤ y) (h : (∀ x : Int, x ≤ x) → ∀ y, q y) (b : Int) : q b",
             "Demo.nested"),
        ]:
            with self.subTest(statement=statement):
                rc, found = self.algebraic(statement, *demo)
                self.assertEqual(found["matches"], [])
                match = next(m for m in found["algebraic_matches"] if m["decl_name"] == theorem)
                self.assertEqual((rc, match["status"]), (0, "proves"), match)
                # What it says is a proof.
                f = self.root / "Check.lean"
                f.write_text(f"import Demo.Basic\nexample : ∀ {statement.rsplit(' : ', 1)[0]}, "
                             f"{statement.rsplit(' : ', 1)[1]} := by\n"
                             f"  intro {' '.join(match['intro'])}\n  {match['proof'].replace('; ', chr(10) + '  ')}\n")
                run = subprocess.run(["lake", "env", "lean", str(f)], cwd=self.root, env=self.env, capture_output=True,
                                     text=True, check=False)
                f.unlink()
                self.assertEqual(run.returncode, 0, run.stdout)

    def test_lookup_up_to_algebra_when_nothing_proves_the_statement(self) -> None:
        self.lemmas("index")
        rc, found = self.algebraic("(x y : Int) (h : x ≤ y) (k : 0 < x) : 2 * x ≤ y + 1", "--import", "Demo.Basic")
        self.assertEqual((rc, found["algebraic_total"]), (1, 0))
        # `Demo.order` has the name of an instance, as `Real.partialOrder`, but its argument shows that it is none.
        rc, found = self.algebraic("(a b : Nat) (h : a ≤ b) : Demo.order b ≤ Demo.order a", "--import", "Demo.Basic")
        self.assertEqual((rc, found["algebraic_total"]), (1, 0))
        # The theorem has the statement's key, but it is not among the imports: only a suggestion.
        rc, found = self.algebraic("(m : Nat) (g : Nat → Nat) (h : ∀ k, g (1 + k) = 2 + g k) : g (1 + m) = 2 + g m",
                                   "--import", "Init")
        self.assertEqual((rc, [m["status"] for m in found["algebraic_matches"]]), (1, ["not imported"]))
        # An identity needs no theorem.
        rc, found = self.algebraic("(x y : Int) : x * (y + 1) = y * x + x", "--import", "Init")
        self.assertEqual((rc, found["identity"], found["algebraic_matches"]), (1, True, []))
        rc, found = self.algebraic("(x y : Int) : x + (y + 1) = y + 1 + x", "--import", "Init")
        self.assertEqual((rc, found["arithmetic_proof"]), (0, "omega"))
        # Without the option, nothing of this is there.
        rc, out = self.lemmas("lookup", "(x y : Int) : x + (y + 1) = y + 1 + x", "--import", "Init", "--json")
        self.assertFalse({"algebra_key", "algebraic_matches"} & set(json.loads(out)))

    def test_an_olean_left_from_another_lean_version_is_not_read(self) -> None:
        """After a toolchain bump Lake leaves the old files in place until it rebuilds each module."""
        self.lemmas("index")
        lib = self.root / ".lake" / "build" / "lib" / "lean" / "Demo"
        built = (lib / "Basic.olean").read_bytes()
        left = built[:40] + b"0" * 40 + built[80:]  # the commit of the Lean that wrote it

        def restore() -> None:
            (lib / "Left.olean").unlink()
            (lib / "Basic.olean").write_bytes(built)

        self.addCleanup(restore)
        for name in ("Basic", "Left"):
            (lib / f"{name}.olean").unlink(missing_ok=True)
            (lib / f"{name}.olean").write_bytes(left)
        rc, out = self.lemmas("index", "--json")
        report = json.loads(out)
        self.assertEqual((rc, report["scanned"], report["other_lean"], report["dropped"]), (0, 0, 2, 0), report)
        rc, out = self.lemmas("lookup", "--name", "swap_add")
        self.assertIn("demo\tDemo.swap_add\tDemo.Basic", out)  # as it was before the bump
        self.assertNotIn("Demo.Left", out)

    def test_lookup_also_searches_other_catalogs_after_the_checkouts_own(self) -> None:
        self.lemmas("index")
        rc, out = self.lemmas("lookup", "(x y : Nat) : x + y = y + x", "--import", "Init", "--json")
        key = json.loads(out)["norm_key"]
        other = self.tmp / "other.sqlite"
        (self.tmp / "x.olean").write_bytes(b"x")
        shared = Catalog(other, home_package="other")
        shared.replace_modules([ModuleFile("Other.Basic", "other", self.tmp / "x.olean")], [
            CatalogRow("Other.Basic", "Other.add_swap", key, "other", "user", True),
            CatalogRow("Other.Basic", "Nat.add_comm", key, "lean4", "user", True),  # also in the checkout's
        ])
        shared.close()

        rc, out = self.lemmas("lookup", "(x y : Nat) : x + y = y + x", "--import", "Init", "--catalog", str(other))
        self.assertEqual(rc, 0, out)
        lines = out.splitlines()
        self.assertIn("other\tOther.add_swap\tOther.Basic", lines)
        self.assertEqual(sum("\tNat.add_comm\t" in line for line in lines), 1)  # the checkout's row only
        self.assertLess(lines.index("lean4\tNat.add_comm\tInit.Data.Nat.Basic"),
                        lines.index("other\tOther.add_swap\tOther.Basic"))

        rc, out = self.lemmas("lookup", "--name", "add_swap", "--catalog", str(other))
        self.assertIn("other\tOther.add_swap\tOther.Basic", out)
        rc, out = self.lemmas("lookup", "--name", "add_swap", "--catalog", str(self.tmp / "none.sqlite"))
        self.assertEqual(rc, 2)

    def test_the_scanner_keeps_one_module_in_memory_at_a_time(self) -> None:
        # Each module's `.olean` files are unmapped once its rows are written. Kept mapped, Lean's own ~2,600
        # modules took 1.1 GB, and a Mathlib + TauCeti checkout 9.7 GB; now about 0.15 GB either way.
        sysroot = find_lean_sysroot()
        lemmas.scan_binary(sysroot)  # built here, so the measurement below sees only the scan
        code = ("import resource, sys; from pathlib import Path; from leanboost.lemmas import _built, scan; "
                "s = Path(sys.argv[1]); rows = scan(s, _built('lean4', s / 'lib' / 'lean')); "
                "rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss; "
                "print(len(rows), rss // (1 << 20) if sys.platform == 'darwin' else rss // 1024)")  # bytes, KiB
        src = str(Path(lemmas.__file__).resolve().parents[1])
        out = subprocess.run([sys.executable, "-c", code, str(sysroot)], env=dict(os.environ, PYTHONPATH=src),
                             capture_output=True, text=True, check=True).stdout.split()
        self.assertGreater(int(out[0]), 50000)
        self.assertLess(int(out[1]), 400, "scanner peak RSS in MiB")


if __name__ == "__main__":
    unittest.main()
