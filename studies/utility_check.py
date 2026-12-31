"""Phase 17. Finite ordinal constraints and an optional null alternative.

Each directed pair x -> y carries no requirement, u(x) <= u(y), or
u(x) < u(y). Integer ranks encode order and ties only. A top form may tie.
"""
from itertools import permutations, product


def rankings(n):
    """Each total preorder has one representation using consecutive ranks."""
    for u in product(range(n), repeat=n):
        if set(u) == set(range(max(u) + 1)):
            yield u


def top(u):
    best = max(u)
    return {x for x, rank in enumerate(u) if rank == best}


def paths(edges, start):
    """Reachable endpoints paired with whether a strict step occurred."""
    seen = set()
    pending = [(start, False)]
    while pending:
        x, improved = pending.pop()
        if (x, improved) in seen:
            continue
        seen.add((x, improved))
        pending.extend((b, improved or strict) for a, b, strict in edges if a == x)
    return seen


def check(vertices, orders, edges):
    # First determine the actual top sets by testing every ranking directly.
    winners = [top(u) for u in orders if all(
        (u[x] < u[y] if strict else u[x] <= u[y]) for x, y, strict in edges
    )]
    # An inconsistent system must contain a cycle with a strict step.
    reach = [paths(edges, x) for x in vertices]
    cycle = any((x, True) in reach[x] for x in vertices)
    assert cycle == (not winners), edges
    if not winners:
        return None

    possible = set.union(*winners)
    sole = set().union(*(w for w in winners if len(w) == 1))
    forced = set.intersection(*winners)
    for x in vertices:
        assert (x in possible) == (not any(s for _, s in reach[x])), (edges, x)
        assert (x in sole) == all(y == x for y, _ in reach[x]), (edges, x)
        assert (x in forced) == all(any(y == x for y, _ in row) for row in reach), (edges, x)
    return len(winners), len(possible), len(sole), len(forced)


def check_null(n, orders):
    """Test every extension by one new option, preserving all old comparisons."""
    extended = list(rankings(n + 1))
    count = 0
    for u in orders:
        old = top(u)
        outcomes = []
        for v in extended:
            if not all((u[x] <= u[y]) == (v[x] <= v[y])
                       for x, y in permutations(range(n), 2)):
                continue
            best = top(v)
            assert (n not in best) == any(v[x] > v[n] for x in range(n)), (u, v)
            outcomes.append(best)
        # For k original levels the null can tie at any of k levels or
        # occupy one of k+1 new positions, including both extremes.
        assert len(outcomes) == 2 * len(set(u)) + 1, u
        assert {n} in outcomes and old | {n} in outcomes and old in outcomes, u
        count += len(outcomes)
    assert count == len(extended)
    return count


def sweep(n):
    vertices = range(n)
    pairs = list(permutations(vertices, 2))
    orders = list(rankings(n))
    totals = [0] * 4
    coherent = systems = 0
    for labels in product(range(3), repeat=len(pairs)):
        systems += 1
        edges = [(x, y, k == 2) for (x, y), k in zip(pairs, labels) if k]
        result = check(vertices, orders, edges)
        if result is not None:
            coherent += 1
            for i, value in enumerate(result):
                totals[i] += value
    return (len(orders), systems, coherent, systems - coherent,
            *totals, check_null(n, orders))


# Reference graph counts from generating compatible labelings per ranking.
EXPECTED = {
    1: (1, 1, 1, 0, 1, 1, 1, 1, 3),
    2: (3, 9, 6, 3, 10, 10, 6, 6, 13),
    3: (13, 729, 178, 551, 442, 366, 162, 210, 75),
}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("Top columns count (coherent system, form) pairs. Sole means possible sole top.")
    print("n | orders | systems | coherent | inconsistent | fits | possible top | sole | forced top | null extensions")
    for size, expected in EXPECTED.items():
        result = sweep(size)
        assert result == expected, (size, result)
        print(" | ".join(map(str, (size, *result))))
    print("All four path tests and all null extensions passed.")
