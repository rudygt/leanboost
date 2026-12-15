"""The config file stands in for the engine and remote variables, under the environment; `remote use` writes it."""

from __future__ import annotations

import io
import os
import shutil
import stat
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from leanboost import config
from leanboost.engine import default_engine
from leanboost.session import main as session_main


class ConfigCase(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-config-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.path = self.tmp / "leanboost" / "config.toml"
        env = patch.dict(os.environ, {"LEANBOOST_CONFIG": str(self.path)})
        env.start()
        self.addCleanup(env.stop)
        for name in config.SETTINGS:
            os.environ.pop(name, None)

    def write(self, text: str) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(text, encoding="utf-8")

    def run_cli(self, *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            rc = session_main(list(argv))
        return rc, out.getvalue()


class TestSetting(ConfigCase):
    def test_no_file_gives_the_default(self) -> None:
        self.assertEqual(config.setting("LEANBOOST_ENGINE", "local"), "local")
        self.assertIsNone(config.setting("LEANBOOST_REMOTE"))

    def test_the_file_fills_in_and_the_environment_wins(self) -> None:
        self.write('engine = "remote"\n\n[remote]\ntarget = "lean-worker"\nssh = "ssh -i ~/k"\n')
        self.assertEqual(config.setting("LEANBOOST_ENGINE"), "remote")
        self.assertEqual(config.setting("LEANBOOST_REMOTE"), "lean-worker")
        self.assertEqual(config.setting("LEANBOOST_REMOTE_SSH"), "ssh -i ~/k")
        self.assertEqual(config.setting("LEANBOOST_REMOTE_BACKEND", "auto"), "auto")
        with patch.dict(os.environ, {"LEANBOOST_REMOTE": "other-host", "LEANBOOST_ENGINE": ""}):
            self.assertEqual(config.setting("LEANBOOST_REMOTE"), "other-host")
            self.assertEqual(config.setting("LEANBOOST_ENGINE"), "remote")  # an empty variable is unset

    def test_a_broken_file_is_an_error_not_silence(self) -> None:
        self.write("engine = \n")
        with self.assertRaises(config.ConfigError):
            config.setting("LEANBOOST_ENGINE")
        self.write("engine = 3\n")
        with self.assertRaisesRegex(config.ConfigError, "must be a string"):
            config.setting("LEANBOOST_ENGINE")
        self.write("[remote]\ntarget = 3\n")
        rc, out = self.run_cli("remote", "status")
        self.assertEqual(rc, 2, out)
        self.assertIn("must be a string", out)

    def test_the_default_engine_comes_from_the_file(self) -> None:
        self.write('engine = "remote"\n[remote]\ntarget = "lean-worker"\nbackend = "local"\n')
        engine = default_engine()
        self.assertEqual(engine.name, "remote")
        self.assertEqual(engine.transport.target, "lean-worker")  # type: ignore[attr-defined]
        self.assertEqual(engine.transport.remote_engine_mode, "local")  # type: ignore[attr-defined]

    def test_save_round_trips_and_only_the_owner_can_read_it(self) -> None:
        data = {"engine": "remote", "other": True, "remote": {"target": 'a "quoted" host', "ssh": "ssh -p 2222"}}
        config.save(data, self.path)
        self.assertEqual(config.load(self.path), data)
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), 0o600)


class TestRemoteUse(ConfigCase):
    def test_use_saves_the_remote_and_turns_on_the_remote_engine(self) -> None:
        rc, out = self.run_cli("remote", "use", "lean-worker", "--ssh", "ssh -i ~/.ssh/k", "--engine", "firecracker")
        self.assertEqual(rc, 0, out)
        self.assertEqual(config.load(self.path), {
            "engine": "remote",
            "remote": {"target": "lean-worker", "ssh": "ssh -i ~/.ssh/k", "backend": "firecracker"},
        })
        self.assertIn("LEANBOOST_REMOTE=lean-worker", out)

    def test_a_new_target_replaces_the_old_ones_ssh_flags(self) -> None:
        self.run_cli("remote", "use", "old", "--ssh", "ssh -i old-key")
        self.run_cli("remote", "use", "new")
        self.assertEqual(config.load(self.path)["remote"], {"target": "new"})

    def test_off_keeps_the_remote_for_remote_commands_but_checks_locally(self) -> None:
        self.write('keep = "me"\n')
        self.run_cli("remote", "use", "lean-worker")
        rc, out = self.run_cli("remote", "use", "--off")
        self.assertEqual(rc, 0, out)
        self.assertEqual(config.load(self.path), {"keep": "me", "remote": {"target": "lean-worker"}})
        self.assertEqual(config.setting("LEANBOOST_ENGINE", "local"), "local")

    def test_remote_commands_default_to_the_saved_remote(self) -> None:
        self.run_cli("remote", "use", "lean-worker", "--ssh", "ssh -p 2222")
        seen = {}

        class Transport:
            def __init__(self, target: str, *, ssh_cmd: str | None, remote_engine_mode: str) -> None:
                seen.update(target=target, backend=remote_engine_mode)
                raise RuntimeError("stop here")

        with patch("leanboost.remote_engine.RemoteTransport", Transport), self.assertRaises(RuntimeError):
            self.run_cli("remote", "status")
        self.assertEqual(seen, {"target": "lean-worker", "backend": "auto"})
        self.assertEqual(config.setting("LEANBOOST_REMOTE_SSH"), "ssh -p 2222")

    def test_without_a_target_anywhere_the_error_names_remote_use(self) -> None:
        rc, out = self.run_cli("remote", "status")
        self.assertEqual(rc, 2, out)
        self.assertIn("remote use", out)


if __name__ == "__main__":
    unittest.main()
