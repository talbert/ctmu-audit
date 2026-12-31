"""Phase 24. Exhaust the total preorders that respect every strict
improvement without losses on two three-level dimensions of value.
"""
from collections import Counter
from itertools import combinations, product


def rankings(remaining, level=0):
    """Assign consecutive ranks starting at the bottom.

    The next tie class must contain only minimal points. Every nonempty
    subset of them works. Checking the immediate predecessors suffices
    because points already ranked form a downward closed set.
    """
    if not remaining:
        yield {}
        return
    minima = sorted((x, y) for x, y in remaining
                    if (x - 1, y) not in remaining and (x, y - 1) not in remaining)
    for size in range(1, len(minima) + 1):
        for layer in combinations(minima, size):
            for rest in rankings(remaining.difference(layer), level + 1):
                yield dict.fromkeys(layer, level) | rest


def check():
    points = tuple(product(range(3), repeat=2))
    scales = list(rankings(set(points)))
    assert len({tuple(r[p] for p in points) for r in scales}) == len(scales) == 197
    classes = Counter(len(set(r.values())) for r in scales)
    assert classes == {5: 1, 6: 14, 7: 56, 8: 84, 9: 42}

    # Check every ordered pair directly, independently of the layer algorithm.
    counts = Counter()
    for a, b in product(points, repeat=2):
        signs = {(r[b] > r[a]) - (r[b] < r[a]) for r in scales}
        if a == b:
            assert signs == {0}
            counts["equal"] += 1
        elif all(x <= y for x, y in zip(a, b)):
            assert signs == {1}
            counts["gain"] += 1
        elif all(x >= y for x, y in zip(a, b)):
            assert signs == {-1}
            counts["loss"] += 1
        else:
            assert signs == {-1, 0, 1}
            counts["conflict"] += 1
    assert counts == {"equal": 9, "gain": 27, "loss": 27, "conflict": 18}
    print("Total preorders respecting improvements without losses:", len(scales))
    print("Counts by number of ranks (5 through 9):", *(classes[k] for k in range(5, 10)))
    print("Ordered pairs with unanimous gain, loss, tie, or all three possible:",
          counts["gain"], counts["loss"], counts["equal"], counts["conflict"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
