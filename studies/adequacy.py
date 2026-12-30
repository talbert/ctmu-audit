"""Finite audit of explanatory coverage. Run with Python 3, no packages needed.

A and B are internal sources. Candidate grounds are A, B and AB, the whole
network. Questions x and y concern local observations, r the governing rule.
Here settling every listed question counts as adequate. This stipulates a
criterion for the test and leaves the choice of questions open to challenge.
"""
from collections import Counter
from itertools import product


GROUNDS = ("A", "B", "AB")
LOCAL = frozenset("xy")
ALL = frozenset("xyr")


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def covers(table, questions=ALL):
    """All adequate grounds, then the inclusion-minimal adequate grounds."""
    good = {g for g in GROUNDS if questions <= table[g]}
    minimal = {g for g in good if not any(set(h) < set(g) for h in good)}
    return good, minimal


def prerequisites(table, good, tally):
    # The empty set is never an account. It answers nothing when both
    # vertices can reach the omitted source and the avoidance set is empty.
    answers = {**table, "": frozenset()}
    for ab, ba in product((False, True), repeat=2):
        edges = {(u, v) for u, v, present in (("A", "B", ab), ("B", "A", ba)) if present}
        closed = {g for g in good if all(u not in g or v in g for u, v in edges)}
        # With two vertices, every reachable vertex has a path of length 0 or 1.
        avoid = {i: "".join(s for s in "AB" if s != i and (s, i) not in edges) for i in "AB"}
        all_fail = all(answers[g] != ALL for g in avoid.values())
        check(not (closed - {"AB"}), all_fail, "avoidance criterion with vacuity")
        check(closed == {"AB"}, all_fail and answers["AB"] == ALL,
              "avoidance criterion with existence")
        tally[ab, ba] += int(closed == {"AB"})
        tally.update(total=1, vacuous=not closed, forced=closed == {"AB"})


def enumerate_tables():
    # Two singleton rows give 2^6 additive tables. Allowing joint answers
    # gives five monotone possibilities per question (including no answer).
    rows = [frozenset(q for q, bit in zip("xyr", bits) if bit)
            for bits in product((0, 1), repeat=3)]
    counts = {"additive": Counter(), "monotone": Counter()}
    graphs = Counter()
    for a, b, ab in product(rows, repeat=3):
        if not (a | b) <= ab:
            continue
        table = dict(zip(GROUNDS, (a, b, ab)))
        local, _ = covers(table, LOCAL)
        good, minimal = covers(table)
        prerequisites(table, good, graphs)
        full = ab == ALL
        forced = minimal == {"AB"}
        # Private means one singleton answers a question that the other
        # cannot answer. Loss means deleting a source removes some answer.
        private = bool(a - b) and bool(b - a)
        loss = bool(ab - b) and bool(ab - a)
        check(bool(good), full, "existence versus whole coverage")
        check(forced, good == {"AB"}, "unique minimum versus only cover")
        check(forced, full and loss, "deletion criterion")
        if private and full:
            check(forced, True, "private questions suffice")
        if ab == a | b:
            check(forced, full and private, "additive converse")
        for family, tally in counts.items():
            if family == "additive" and ab != a | b:
                continue
            tally.update(total=1, locals=bool(local), gap=bool(local) and not full,
                         full=full, whole=forced, one_part=not forced and len(minimal) == 1,
                         both_parts=minimal == {"A", "B"}, private=full and private)

    fields = ("total", "locals", "gap", "full", "whole", "one_part", "both_parts", "private")
    expected = {"additive": (64, 36, 9, 27, 12, 14, 1, 12),
                "monotone": (125, 80, 16, 64, 49, 14, 1, 18)}
    print("Two sources, three questions. Monotone includes additive. Gap = locals only.")
    print("Family    total locals gap full | minimal covers: AB / A or B / A and B | full + private")
    for family, tally in counts.items():
        result = tuple(tally[k] for k in fields)
        check(result, expected[family], family)
        print(f"{family:9} %5d %6d %3d %4d | %18d %8d %10d | %14d" % result)
    graph_totals = tuple(graphs[k] for k in ("total", "vacuous", "forced"))
    by_edges = tuple(graphs[k] for k in product((False, True), repeat=2))
    check(graph_totals, (500, 244, 225), "table and graph pairs")
    check(by_edges, (49, 56, 56, 64), "forced whole by prerequisite graph")
    print("Avoidance test: %d table/graph pairs, %d with no account, %d forcing AB."
          % graph_totals)
    print("AB forced (no edges, B->A, A->B, both):", *by_edges)


def determined(records):
    """A question is settled if all worlds with identical records agree on it."""
    worlds = list(product((0, 1), repeat=4))  # x, y, rule index r, auxiliary bit z
    readings = {w: dict(zip("AB", records(*w))) for w in worlds}
    table = {}
    for g in GROUNDS:
        pairs = [(u, v) for u, v in product(worlds, repeat=2)
                 if all(readings[u][s] == readings[v][s] for s in g)]
        table[g] = {q for i, q in enumerate("xyr") if all(u[i] == v[i] for u, v in pairs)}
    return table


def witnesses():
    # Each row is derived from records over 16 alternatives. The last case
    # uses agreement between two flags to identify which rule operates.
    cases = [
        ("Rule missing",    lambda x, y, r, z: (x, y),                   ("x", "y", "xy"),    set(), set()),
        ("Network needed",  lambda x, y, r, z: (x, (y, r)),              ("x", "yr", "xyr"),  {"AB"}, {"AB"}),
        ("A suffices",      lambda x, y, r, z: ((x, y, r), y),           ("xyr", "y", "xyr"), {"A", "AB"}, {"A"}),
        ("Either suffices", lambda x, y, r, z: ((x, y, r), (x, y, r)),   ("xyr",)*3,           set(GROUNDS), {"A", "B"}),
        ("Compare flags",   lambda x, y, r, z: ((x, y, z), (x, y, z == r)),
         ("xy", "xy", "xyr"), {"AB"}, {"AB"}),
    ]
    print("Records over 16 alternatives per case. Questions answered by A / B / AB.")
    for name, records, answers, expected, minima in cases:
        table = determined(records)
        check(table, dict(zip(GROUNDS, map(set, answers))), name)
        good, minimal = covers(table)
        check((good, minimal), (expected, minima), name)
        print(f"{name:16} {' / '.join(answers):15} minima = {','.join(sorted(minimal)) or 'none'}")


if __name__ == "__main__":
    enumerate_tables()
    witnesses()
