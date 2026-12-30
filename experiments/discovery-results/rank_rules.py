"""Reorder recorded FLT rule families. This never runs Lean or changes the historical outcomes."""
import csv
from pathlib import Path


def load():
    with Path(__file__).with_name("rule-yield.tsv").open(encoding="utf-8") as f:
        return [{k: int(v) for k, v in r.items() if k != "template"}
                for r in csv.DictReader(f, delimiter="\t")]


def rank(rows, by):
    return sorted(rows, key=lambda x: (-x[by], x["rule"]))


def at_sites(order, budget):
    """Expected recorded savings if the final family is sampled uniformly at random."""
    total = 0.0
    for row in order:
        count = min(budget, row["sites"])
        total += row["saved"] * count / row["sites"]
        budget -= count
        if not budget:
            return total
    raise ValueError("budget exceeds the recorded sites")


if __name__ == "__main__":
    data = load()
    totals = [sum(r[key] for r in data) for key in ("sites", "screen_pass", "retained", "saved")]
    if totals != [943, 792, 784, 901]:
        raise ValueError("ledger does not match the combined checkpoint")
    for row in data:
        row["per_site"] = row["potential"] / row["sites"]
    for label, group in [("multi", [x for x in data if x["per_site"] > 1]),
                         ("single", [x for x in data if x["per_site"] == 1])]:
        sites, retained, saved = (sum(r[key] for r in group) for key in ("sites", "retained", "saved"))
        print(f"{label}: {retained}/{sites} kept, {saved} tokens, {saved/sites:.2f} per site")
    print("order           sites@4   saved@4    sites@10   saved@10    expected at 600 sites")
    for field in ("training_files", "sites", "potential", "per_site", "saved"):
        order = rank(data, field)
        totals = [sum(r[key] for r in order[:n]) for n in (4, 10) for key in ("sites", "saved")]
        print(f"{field:16} {totals[0]:6} {totals[1]:9} {totals[2]:11} {totals[3]:10} "
              f"{at_sites(order, 600):24.1f}")
