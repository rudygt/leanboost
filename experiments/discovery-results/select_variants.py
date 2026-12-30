"""Pick one measured variant per proof, maximizing saved tokens under a heartbeat ceiling."""
import json
from pathlib import Path


def select(profiles, max_extra):
    # At equal token savings only the cheapest heartbeat delta can help a later choice.
    states = {0: (0, {})}
    for owner, variants in profiles.items():
        base_tokens, base_cost = variants["control"]
        next_states = {}
        for label, (tokens, cost) in variants.items():
            cut = base_tokens - tokens
            if cut < 0:
                continue
            for total, (expense, choices) in states.items():
                saved, extra = total + cut, expense + cost - base_cost
                if saved not in next_states or extra < next_states[saved][0]:
                    next_states[saved] = extra, {**choices, owner: label}
        states = next_states
    feasible = [saved for saved, (extra, _) in states.items() if extra <= max_extra]
    if not feasible:
        raise ValueError("no combination meets the heartbeat budget")
    best = max(feasible)
    return best, *states[best]


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("psi.json").read_text())
    saved, delta, picks = select(data, -649601)
    print(json.dumps(dict(tokens_saved=saved, predicted_extra_heartbeats=delta, variants=picks), indent=2))
