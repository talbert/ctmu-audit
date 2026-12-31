"""Phase 26. Enumerate local decisions independently of the projection test."""
from itertools import combinations, product


def partitions(n):
    """Number classes by first appearance, retaining all candidate labels."""
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for label in range(max(prefix, default=-1) + 2):
            yield prefix + (label,)


def tables(views, k):
    """Each local reading permits a subset of k possible certificate values.

    Accept a candidate if the subsets at its readings have a common bit.
    With k=1 these are ordinary local yes/no tables.
    """
    assert views and k > 0
    rows = list(zip(*views, strict=True))
    widths = [max(v) + 1 for v in views]
    choices = [product(range(1 << k), repeat=w) for w in widths]
    outcomes = set()
    for tests in product(*choices):
        accepted = set()
        for x, row in enumerate(rows):
            mask = (1 << k) - 1
            for test, reading in zip(tests, row):
                mask &= test[reading]
            if mask:
                accepted.add(x)
        outcomes.add(frozenset(accepted))
    return outcomes


def exact_by_projections(views, goal):
    """Can every excluded candidate be rejected at some local view?"""
    possible = [{v[y] for y in goal} for v in views]
    for x, row in enumerate(zip(*views, strict=True)):
        if x not in goal and all(r in p for r, p in zip(row, possible)):
            return False
    return True


def pairs():
    parts = list(partitions(4))
    assert len(set(parts)) == len(parts) == 15
    goals = {frozenset(g) for n in range(5) for g in combinations(range(4), n)}
    direct = certified = all_direct = distributed = all_certified = 0
    for views in product(parts, repeat=2):
        one = tables(views, 1)
        two = tables(views, 2)
        assert one == {g for g in goals if exact_by_projections(views, g)}
        assert two == {a | b for a in one for b in one}
        # On this domain two values already realize every union of
        # indistinguishability classes for the joint observation.
        rows = list(zip(*views))
        assert two == {g for g in goals if {rows[x] for x in g}.isdisjoint(
            rows[x] for x in range(4) if x not in g)}
        isolated = all(any(v.count(v[x]) == 1 for v in views) for x in range(4))
        assert (one == goals) == isolated
        assert (two == goals) == (len(set(rows)) == 4)
        direct += len(one)
        certified += len(two)
        all_direct += one == goals
        distributed += one == goals and all(len(set(v)) < 4 for v in views)
        all_certified += two == goals
    assert (direct, certified) == (2326, 2614)
    assert (all_direct, distributed, all_certified) == (35, 6, 113)
    print("225 ordered pairs of views x 16 rules. Direct, two values:", direct, certified)
    print("Pairs realizing all rules directly, directly with neither view injective,",
          "with two values:", all_direct, distributed, all_certified)


def minimum(views, goal):
    """Minimum number of direct sets covering a nonempty goal without overshoot."""
    pieces = [p for p in tables(views, 1) if p and p <= goal]
    for k in range(1, len(goal) + 1):
        if any(frozenset().union(*cover) == goal for cover in combinations(pieces, k)):
            return k
    return None


def coordinates():
    cube = list(product(range(2), repeat=3))
    # A view reads a fixed subset of coordinates. Encode unread bits as zero.
    views = [tuple(x & mask for x in range(8)) for mask in range(8)]
    # Renumber possible readings consecutively for table enumeration.
    views = [tuple(sorted(set(v)).index(r) for r in v) for v in views]
    parity = frozenset(i for i, bits in enumerate(cube) if sum(bits) % 2 == 0)
    for a, b in product(range(8), repeat=2):
        one = tables((views[a], views[b]), 1)
        assert (len(one) == 256) == (parity in one) == (7 in (a, b))
    bits = list(zip(*cube))
    equality = list(product(range(3), repeat=2))
    diagonal = frozenset(i for i, (a, b) in enumerate(equality) if a == b)
    costs = minimum(bits, parity), minimum(list(zip(*equality)), diagonal)
    assert costs == (4, 3)
    print("64 coordinate pairs. Minimum shared values for parity (3 separate bits)",
          "and equality (two ternary views):", *costs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    pairs()
    coordinates()
