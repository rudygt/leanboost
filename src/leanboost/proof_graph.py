"""Read the M/N/T graph stream. Keep one module in memory, then discard its node IDs."""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Iterable, Iterator
from typing import NamedTuple
from urllib.parse import unquote

ARITY = {"const": 0, "sort": 0, "lit": 0, "bvar": 0, "fvar": 0, "mvar": 0,
         "proj": 1, "metadata": 1, "app": 2, "lam": 2, "forall": 2, "let": 3}
BINDERS = {"let", "lam", "forall"}


class Node(NamedTuple):
    kind: str
    label: str
    levels: str
    children: tuple[int, ...]


Graph = list[Node]


class Binder(NamedTuple):
    typ: int
    value: int | None = None  # a let binding can be unfolded in a proof


Context = tuple[Binder, ...]


class Skip(Exception):
    """This expression is outside the bounded fragment language."""


def parse(lines: Iterable[str]) -> Iterator[tuple[str, str, Graph, int, int]]:
    module = ""
    graph: Graph = []
    for no, line in enumerate(lines, 1):
        match line.rstrip("\r\n").split("\t"):
            case ["M", name] if name:
                module, graph = name, []
            case ["N", index, kind, label, levels, _, *children] if module:
                refs = tuple(map(int, children))
                if (int(index) != len(graph) or ARITY.get(kind) != len(refs)
                        or any(ref < 0 or ref >= len(graph) for ref in refs)
                        or (kind == "bvar" and not label.isdecimal())):
                    raise ValueError(f"invalid node at line {no}")
                graph.append(Node(kind, unquote(label), unquote(levels), refs))
            case ["T", owner, typ, value] if module and owner:
                if not (0 <= int(typ) < len(graph) and 0 <= int(value) < len(graph)):
                    raise ValueError(f"invalid theorem roots at line {no}")
                yield module, unquote(owner), graph, int(typ), int(value)
            case _:
                raise ValueError(f"invalid graph record at line {no}")


def head(graph: Graph, node: int) -> str:
    while graph[node].kind == "app":
        node = graph[node].children[0]
    n = graph[node]
    return n.label if n.kind == "const" else f"<{n.kind}>"


def bindings(graph: Graph, root: int) -> Iterator[tuple[int, Context, int, int]]:
    """One occurrence per binding and type context. Lean also encodes have as (fun h => ...) v."""
    work: list[tuple[int, Context]] = [(root, ())]
    seen: set[tuple[int, Context]] = set()
    while work:
        i, ctx = work.pop()
        if (i, ctx) in seen:
            continue
        seen.add((i, ctx))
        k, _, _, cs = graph[i]
        if k == "let":
            yield i, ctx, cs[0], cs[1]
        elif k == "app" and graph[cs[0]].kind == "lam":
            yield i, ctx, graph[cs[0]].children[0], cs[1]
        if k in BINDERS:
            local = Binder(cs[0], cs[1] if k == "let" else None)
            work.append((cs[-1], (*ctx, local)))
            cs = cs[:-1]
        work.extend((child, ctx) for child in cs)


def encode(g: Graph, root: int, base: int, slot: Callable[[int], str], limit: int = 40) -> list:
    """Postorder DAG. Local binders stay de Bruijn indices. Outer ones use shared slots."""
    memo: dict[tuple[int, int], int] = {}
    ids: dict[tuple, int] = {}

    def visit(i: int, depth: int) -> int:
        if (i, depth) in memo:
            return memo[i, depth]
        if len(memo) >= limit:
            raise Skip
        memo[i, depth] = -1  # reserve budget before recursing, even on a deep chain
        kind, label, levels, children = g[i]
        if kind in {"fvar", "mvar"}:
            raise Skip
        if kind == "bvar" and int(label) >= depth:
            b = base - 1 - int(label) + depth
            if b < 0:
                raise Skip
            kind, label = "slot", slot(b)
        edges = tuple(visit(child, depth + int(kind in BINDERS and j == len(children)-1))
                      for j, child in enumerate(children))
        ident = ids.setdefault((kind, label, levels, edges), len(ids))
        memo[i, depth] = ident
        return ident

    visit(root, 0)
    return list(ids)


def pack(data: object) -> str:
    return json.dumps(data, ensure_ascii=False, separators=(",", ":"))


def key(data: object) -> str:
    return hashlib.sha256(pack(data).encode()).hexdigest()


def shape(graph: Graph, ctx: Context, target: int) -> tuple[list, dict[int, str]]:
    """Include the full dependency closure of slot types, or skip the goal."""
    names: dict[int, str] = {}
    order: list[int] = []

    def assign(b: int) -> str:
        if b not in names:
            order.append(b)
            names[b] = f"x{len(names)}"
        return names[b]

    goal = encode(graph, target, len(ctx), assign, 64)
    types = []
    for b in order:  # dependent types may append further slots
        if len(order) > 12:
            raise Skip
        typ, value = ctx[b]
        types.append([encode(graph, typ, b, assign),
                      None if value is None else encode(graph, value, b, assign)])
    return [goal, types], names


def describe(graph: Graph, ctx: Context, typ: int, value: int) -> dict:
    goal, slots = shape(graph, ctx, typ)
    facts: dict[int, str] = {}
    evidence = {}
    for b, (t, _) in enumerate(ctx):
        if b in slots or graph[t].kind != "app":
            continue
        try:
            body = encode(graph, t, b, slots.__getitem__)
        except (Skip, KeyError):
            continue
        if not any(n[0] == "slot" for n in body):
            continue
        facts[b] = key(body)
        evidence[facts[b]] = body

    needs: list[str] = []

    def use(b: int) -> str:
        if b in slots:
            return slots[b]
        if b not in facts:
            raise Skip
        fact = facts[b]
        if fact not in needs:
            needs.append(fact)
        return f"h{needs.index(fact)}"

    via = head(graph, value)
    term = None
    if not via.startswith(("<", "_")) and "._" not in via:
        try:
            term = encode(graph, value, len(ctx), use, 48)
        except Skip:
            needs.clear()
    return dict(goal=goal, key=key(goal), head=head(graph, typ), via=via, facts=evidence,
                term=term, needs=needs, recipe=key([goal, term, needs]) if term else None)
