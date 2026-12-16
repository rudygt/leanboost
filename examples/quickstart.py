from pathlib import Path
from leanboost import Client

project = Path(".")
path = Path("Example.lean")
original = (project / path).read_text(encoding="utf-8")

with Client(project=project) as lean:
    print(lean.goals(path, line=2).goals)
    attempts = lean.try_many(
        path, line=2, tactics=["rfl", "exact False"], stop_on_proved=False
    )
    for attempt in attempts:
        print(attempt.index, attempt.tactic, attempt.status)

    winner = next(a for a in attempts if a.proved)
    candidate = original.replace("  sorry", "  " + winner.tactic, 1)
    result = lean.check(path, text=candidate)
    for diagnostic in result.diagnostics:
        print(diagnostic.line, diagnostic.col, diagnostic.message)
    assert result.ok

assert (project / path).read_text(encoding="utf-8") == original
