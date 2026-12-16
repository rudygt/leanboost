"""Keep the developer's own `~/.config/leanboost/config.toml` out of the tests: a saved `engine = "remote"` would send
every test daemon to their remote."""

import os
import tempfile
from pathlib import Path

os.environ["LEANBOOST_CONFIG"] = str(Path(tempfile.gettempdir()) / f"leanboost-tests-{os.getpid()}-no-config.toml")
