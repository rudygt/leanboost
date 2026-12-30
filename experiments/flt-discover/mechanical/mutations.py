"""Deterministic FLT proof-body rewrites. The caller must still check every candidate."""
import re
from types import SimpleNamespace


def rewrites(decl, builtin):
    """Yield distinct edits to a single tactic proof, with unchanged declaration prefix."""
    before, sep, body = decl.rstrip("\n").partition(":= by")
    if not sep or not body.strip() or "--" in decl or "/-" in decl:
        return
    head = before + ":= "
    seen = {decl.rstrip("\n")}

    def offer(rule, code):
        code = code.rstrip()
        if code.startswith(head) and code not in seen and code[len(head):].strip():
            seen.add(code)
            yield rule, code + "\n"

    def term(rule, expr):
        yield from offer(rule, head + expr)

    def tactic(rule, start, end, replacement=""):
        yield from offer(rule, head + "by" + body[:start] + replacement + body[end:])

    base = builtin(SimpleNamespace(target_source=decl))
    if base and base.replacement:
        yield from offer("builtin", base.replacement)
    one = body.strip()
    if "\n" not in one and ";" not in one:
        if one.startswith("exact "):
            yield from term("exact-term", one[6:])
        if one.startswith("simpa using "):
            yield from term("simpa-term", one[12:])
        if one in ("rfl", "trivial"):
            yield from term("term", one)
        if one in ("simp", "grind", "tauto", "positivity", "omega", "simp_all", "norm_num"):
            yield from term("default-argument", "By." + one)
    for m in re.finditer(r"(?m)^( +)have (?:\w+ )?: [^\n]+ = (\w+) := ([^\n]+)\n\1subst \2 *$", body):
        yield from tactic("cases-equality", *m.span(), m[1] + "cases " + m[3])
    for m in re.finditer(r"(?m)^ +(?:clear|rename_i|change|show|skip|dsimp|unfold)\b[^\n]*\n", body):
        yield from tactic("drop-line", *m.span())
    for m in re.finditer(r"(?<![\w.])simpa(?: +\[[^\[\]\n]*\])? +using ", body):
        yield from tactic("simpa-exact", *m.span(), "exact ")
    for m in re.finditer(r" <\|(?= )|(?<=simp) only\b", body):
        yield from tactic("drop-operator", *m.span())
    for m in re.finditer(r"(?m)^([ ]*)apply ([\w.]+)\n\1rfl *$", body):
        yield from tactic("apply-rfl", *m.span(), m[1] + "exact " + m[2] + " rfl")
    for m in re.finditer(r"(?<![\w.])(simp_all|simp|grind|norm_num|simpa|rw)( only)? +\[([^\[\]\n]+)\]", body):
        if m[1] != "rw":
            yield from tactic("drop-hints", *m.span(), m[1])
        parts = [x.strip() for x in m[3].split(",")]
        if len(parts) > 1 and not re.search(r"[()⟨⟩{}]", m[3]):
            for i in range(len(parts)):
                yield from tactic("drop-hint", *m.span(3), ", ".join(parts[:i] + parts[i+1:]))
    if "\n" in one:
        for i, line in enumerate(body.splitlines(keepends=True)):
            if re.fullmatch(r"  (?:simp|rw|grind|rfl|assumption|tauto|have :=)\b[^\n]*\n?", line):
                start = sum(map(len, body.splitlines(keepends=True)[:i]))
                yield from tactic("drop-step", start, start + len(line))
    if len(one) <= 300:
        for expr in ("rfl", "By.simp", "By.grind"):
            yield from term("short-term", expr)
