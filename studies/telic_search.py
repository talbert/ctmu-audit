"""Three-history test of simultaneous selection. Run with Python 3.

Each candidate history supplies a menu, law and preference order. The
generator assigning those rows remains an input. The law acts within
a row held fixed, a different operation from regenerating the context.
Counts describe bounded possibilities and carry no probability measure.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from typing import NamedTuple

X = (0, 1, 2)
PERMS = tuple(permutations(X))


class Row(NamedTuple):
    menu: tuple
    law: tuple
    order: tuple  # Best first


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def contexts():
    # Off-menu entries are immaterial. Fix an omitted state and rank it last
    # so that every feasible law and ranking appears exactly once per menu.
    for menu in (*combinations(X, 2), X):
        omitted = tuple(x for x in X if x not in menu)
        for images in product(menu, repeat=len(menu)):
            law = list(X)
            for x, y in zip(menu, images):
                law[x] = y
            for ranking in permutations(menu):
                yield Row(menu, tuple(law), ranking + omitted)


def accepts(h, row):
    return row.order[0] == h and row.law[h] == h


def solutions(table):
    return tuple(h for h in X if accepts(h, table[h]))


def unrestricted(rows):
    # Precompute the two tests on each row, then visit every labeled table.
    flags = []
    for h in X:
        winners = [r for r in rows if r.order[0] == h]
        flags.append([accepts(h, r) for r in rows])
        # Two pairs containing h and one triple. On a triple, h can be
        # ranked first in two ways. Fixing h leaves 2 or 9 free law choices.
        check((len(winners), sum(flags[h])), (2*4 + 2*27, 2*2 + 2*9), "row counts")
    counts = Counter(map(sum, product(*flags)))
    expected = (164**3, 3*22*164**2, 3*22**2*164, 22**3)
    check(tuple(counts[k] for k in range(4)), expected, "independent rows")

    # Burnside's lemma for simultaneous renaming of inputs and outputs.
    # A transposition fixes one history whose strict total order would then
    # have to be invariant, which is impossible. Either three-cycle fixes
    # exactly the tables obtained by transporting row zero around the cycle.
    fixed = (164, 0, 0, 22)
    classes = tuple((n + 2*m) // 6 for n, m in zip(expected, fixed))
    check(classes, (735212, 295856, 39688, 1782), "unrestricted classes")
    report("All", expected, classes)


def improving(row):
    rank = row.order.index
    return all(rank(row.law[x]) <= rank(x) for x in row.menu)


@cache
def differences(a, b):
    common = set(a.menu).intersection(b.menu)
    law = any(a.law[x] != b.law[x] for x in common)
    order = ([x for x in a.order if x in common] !=
             [x for x in b.order if x in common])
    return law, order


def varies(table):
    if len({r.menu for r in table}) < 2:
        return False
    # Witnesses for changing the law and reversing a preference may differ.
    laws, ranks = zip(*(differences(a, b) for a, b in combinations(table, 2)))
    return any(laws) and any(ranks)


@cache
def recovery(row):
    # With strict improvement on moves, every orbit stabilizes in <= 2 steps.
    if not all(row.law[row.law[x]] == row.order[0] for x in row.menu):
        return None
    return 1 if all(row.law[x] == row.order[0] for x in row.menu) else 2


@cache
def rename(row, p):
    f = list(X)
    for x in X:
        f[p[x]] = p[row.law[x]]
    return Row(tuple(sorted(p[x] for x in row.menu)), tuple(f),
               tuple(p[x] for x in row.order))


def orbit(table):
    return {tuple(rename(table[p.index(h)], p) for h in X) for p in PERMS}


def report(name, counts, classes):
    print(f"{name}: {sum(counts)} labeled {counts}, {sum(classes)} classes {classes}")


def restricted(rows):
    candidates = [[r for r in rows if h in r.menu and improving(r)] for h in X]
    check([len(c) for c in candidates], [44]*3, "feasible improving rows")
    counts = [0]*4
    convergent = [0]*4
    representatives = set()
    for table in product(*candidates):
        if not varies(table):
            continue
        k = len(solutions(table))
        check(k, sum(r.order[0] == h for h, r in enumerate(table)), "best is stationary")
        counts[k] += 1
        if all(recovery(r) is not None for r in table):
            convergent[k] += 1
        copies = orbit(table)
        check(len(copies), 6, "distinct renamings")
        representatives.add(min(copies))

    for label, tally, expected, require_recovery in (
        ("Varying and improving", counts, (7854, 13044, 9660, 2298), False),
        ("Also reaches top", convergent, (486, 774, 606, 150), True),
    ):
        classes = [0]*4
        for table in representatives:
            if not require_recovery or all(recovery(r) is not None for r in table):
                classes[len(solutions(table))] += 1
        check(tuple(tally), expected, label)
        check([6*n for n in classes], tally, "count by orbit")
        report(label, tuple(tally), tuple(classes))


def examples(rows):
    a = Row((0, 1), (0, 0, 2), (0, 1, 2))
    b = Row(X, (2, 1, 1), (1, 2, 0))
    c = Row(X, (1, 1, 1), (1, 0, 2))
    two = (a, b, c)
    one = (a, Row(X, (0, 2, 0), (0, 2, 1)), c)
    cycle = (Row((0, 1), (1, 1, 2), (1, 0, 2)),
             Row(X, (2, 2, 2), (2, 1, 0)), Row(X, (0, 0, 0), (0, 1, 2)))
    for table, expected in ((cycle, ()), (one, (0,)), (two, (0, 1))):
        check(varies(table), True, "active variation")
        for h, r in enumerate(table):
            check(r in rows and h in r.menu and improving(r) and recovery(r) is not None,
                  True, "example in strongest family")
        check(solutions(table), expected, "example")

    # Transport the sensor and common reset state with every relabeling.
    # A reset probes the held law. It does not regenerate a new row.
    for p in PERMS:
        bright = {p[0], p[1]}
        reset = p[0]
        pair = (rename(a, p), rename(b, p))
        check(tuple(p[r.order[0]] in bright for r in (a, b)), (True, True), "at rest")
        check(tuple(recovery(r) for r in pair), (1, 2), "worst recovery times")
        check(all(reset in r.menu for r in pair), True, "common reset")
        check(tuple(r.law[reset] in bright for r in pair), (True, False), "next reading")
    print("Examples: cycle (), unique (0,), rivals (0, 1).")
    print("Rivals under all renamings: sensor 1/1 at rest, 1/0 after reset, recovery 1/2.")


if __name__ == "__main__":
    rows = tuple(contexts())
    check((len(rows), len(set(rows))), (186, 186), "distinct contexts")
    print("Counts by number of equilibria (0, 1, 2, 3). Classes identify state renamings.")
    unrestricted(rows)
    restricted(rows)
    examples(rows)
