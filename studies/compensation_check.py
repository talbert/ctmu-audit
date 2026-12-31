"""Two acts, three labeled responses each, and one common order on values."""
from itertools import product


def check(label, n, le, expected):
    values = range(n)
    goals = []
    for bits in product((False, True), repeat=n):
        if all(not (bits[x] and le(x, y)) or bits[y] for x in values for y in values):
            goals.append({x for x in values if bits[x]})

    menus = []
    for row in product([None, *values], repeat=3):
        # Missing values indicate unavailable responses. Keep labels for reuse.
        feasible = {i for i, x in enumerate(row) if x is not None}
        if feasible:
            attained = {row[i] for i in feasible}
            possible = {k for k, goal in enumerate(goals) if goal & attained}
            menus.append((row, feasible, attained, possible))

    compensates = mutual = common_best = no_greatest = 0
    strict_reuse = strict_overlap = rescued = 0
    for (a, ra, va, ga), (b, rb, vb, gb) in product(menus, repeat=2):
        covers = all(any(le(x, y) for y in vb) for x in va)
        assert covers == (ga <= gb)
        compensates += covers
        both = covers and all(any(le(y, x) for x in va) for y in vb)
        mutual += both

        # Use the greatest value across both menus, not a merely maximal value.
        union = va | vb
        best = {y for y in union if all(le(x, y) for x in union)}
        if best:
            common = bool(best & va and best & vb)
            assert common == both
            common_best += common
        else:
            no_greatest += both

        shared = ra & rb
        if shared and all(le(b[i], a[i]) and not le(a[i], b[i]) for i in shared):
            strict_overlap += 1
            if rb <= ra:
                strict_reuse += 1
                maximal = [i for i in rb if all(not le(b[i], y) or le(y, b[i]) for y in vb)]
                assert maximal and not covers
                assert all(not le(a[i], y) for i in maximal for y in vb)
            elif both:
                rescued += 1

        # Losing at the common response yet recovering the same top value.
        if a == (n - 1, 0, None) and b == (0, None, n - 1):
            assert shared == {0} and both and best == {n - 1}
        # Both cover every goal achieved by the other despite no greatest value.
        if label == "diamond" and a == b == (1, 2, None):
            assert both and not best

    assert (len(menus) ** 2, len(goals), compensates, mutual, common_best, no_greatest,
            strict_overlap, strict_reuse, rescued) == expected
    print(label, "ordered pairs, upward goals:", len(menus) ** 2, len(goals))
    print("B covers A, mutual, shared greatest, mutual without greatest:",
          compensates, mutual, common_best, no_greatest)
    print("A strictly better on nonempty overlap, with full reuse, with mutual coverage:",
          strict_overlap, strict_reuse, rescued)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check("chain", 3, lambda x, y: x <= y,
          (3969, 4, 2874, 1779, 1779, 0, 657, 279, 138))
    check("diamond", 4, lambda x, y: x & y == x,
          (15376, 6, 9735, 4816, 4492, 324, 2015, 875, 288))
