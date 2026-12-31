"""Phase 20. Check positive explanatory dependencies on three questions.

A bit records whether an adequate answer is available. Bit 0 is the target.
Each rule is a family of minimal sufficient sets of answered questions.
The empty family never succeeds. An empty premise set always succeeds.
"""
from itertools import product

FULL = 0b111
TARGET = 0b001
STATES = range(FULL + 1)


def tables_by_rule():
    # Enumerate all 256 truth tables independently of clause evaluation.
    # For a monotone table its minimal true inputs form an antichain.
    tables = {}
    for table in product((False, True), repeat=len(STATES)):
        if any(table[x] and not table[y] for x in STATES for y in STATES
               if x & y == x):
            continue
        true = [x for x in STATES if table[x]]
        family = tuple(x for x in true if not any(y != x and y & x == y for y in true))
        assert family not in tables
        tables[family] = table
    return tables


def works(family, state):
    return any(state & required == required for required in family)


def target_test(system, assume):
    # Suppress the target rule. Withhold the target and iterate from
    # empty, or assume it and iterate from full. Then test the rule once.
    state = FULL if assume else 0
    for _ in range(3):  # Two free bits can change, then a stability check.
        new = TARGET if assume else 0
        for j in (1, 2):
            if works(system[j], state):
                new |= 1 << j
        if new == state:
            return works(system[0], state)
        state = new
    raise AssertionError(system)


def check():
    tables = tables_by_rule()
    assert len(tables) == 20
    assert all(works(r, x) == table[x] for r, table in tables.items() for x in STATES)
    counts = [0, 0, 0]  # absent from all fixed points, optional, forced
    coverage = [0, 0, 0]
    for system in product(tables, repeat=3):
        # Check all eight assignments directly against the three equations.
        fixed = [x for x in STATES if all(tables[r][x] == bool(x & (1 << j))
                                         for j, r in enumerate(system))]
        assert fixed
        forced = all(x & TARGET for x in fixed)
        possible = any(x & TARGET for x in fixed)
        assert forced == target_test(system, False), system
        assert possible == target_test(system, True), system
        index = int(forced) + int(possible)
        counts[index] += 1

        # Compare joint coverage to answering each question in some
        # fixed point, allowing a different witness for each question.
        each = all(any(x & bit for x in fixed) for bit in (1, 2, 4))
        assert each == (FULL in fixed) == all(system), system
        if each:
            coverage[index] += 1

    assert counts == [683, 6634, 683]
    assert coverage == [0, 6225, 634]
    print("Systems, target impossible, optional, forced:", sum(counts), *counts)
    print("Full coverage possible, same split:", sum(coverage), *coverage)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
