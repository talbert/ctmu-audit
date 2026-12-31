"""Phase 16. Finite generation graphs with designated seed 0.

An edge a -> b represents direct generation. Reaching every vertex tests
scope within the supplied graph. The graph's existence is a separate issue.
"""
from itertools import combinations, combinations_with_replacement, product


def subsets(items):
    for k in range(1, len(items) + 1):
        for xs in combinations(items, k):
            yield frozenset(xs)


def positive(edges, start):
    """Begin with the first edge. A vertex reaches itself only via a cycle."""
    seen = set()
    pending = list(edges[start])
    while pending:
        x = pending.pop()
        if x not in seen:
            seen.add(x)
            pending.extend(edges[x])
    return seen


def check(edges, cuts):
    vertices = range(len(edges))
    reach = [positive(edges, x) for x in vertices]
    sources = {x for x in vertices if len(reach[x]) == len(vertices)}

    # Search backward for pair witnesses, independently of the forward search.
    reverse = [{x for x in vertices if y in edges[x]} for y in vertices]
    ancestors = [positive(reverse, y) for y in vertices]
    pairwise = all(ancestors[x] & ancestors[y]
                   for x, y in combinations_with_replacement(vertices, 2))
    assert bool(sources) == pairwise
    assert (0 in sources) == (bool(sources) and ancestors[0] <= reach[0])

    # This check only examines direct edges. The seed's loop handles 0 itself.
    enters = all(any(x not in cut and edges[x] & cut for x in vertices)
                 for cut in cuts)
    assert (0 in sources) == enters
    return sources


def controls():
    # Each item generates itself. The first two graphs are weakly connected.
    assert check([{0, 2}, {1, 2}, {2}], list(subsets([1, 2]))) == set()
    assert check([{0}, {0, 1}], list(subsets([1]))) == {1}
    assert check([{0, 1}, {1, 2}, {2}], list(subsets([1, 2]))) == {0}
    assert check([{0, 1}, {0}], list(subsets([1]))) == {0, 1}
    assert positive([{1}, {1}], 0) == {1}


def sweep(n):
    vertices = range(n)
    cuts = list(subsets(range(1, n)))
    counts = [0] * 6
    # Nonempty rows ensure every item produces. Their union checks receipt.
    for edges in product(subsets(vertices), repeat=n):
        if 0 not in edges[0] or len(frozenset.union(*edges)) != n:
            continue
        sources = check(edges, cuts)
        every_loop = all(x in edges[x] for x in vertices)
        for i, value in enumerate((1, bool(sources), 0 in sources)):
            counts[i] += value
            if every_loop:
                counts[i + 3] += value
    return tuple(counts)


# Reference counts from a separate bit-mask transitive closure computation.
EXPECTED = {
    1: (1, 1, 1, 1, 1, 1),
    2: (5, 4, 3, 4, 3, 2),
    3: (161, 143, 105, 64, 51, 32),
    4: (23045, 21786, 16875, 4096, 3614, 2432),
}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    controls()
    print("Positive paths. A source reaches every item, including itself.")
    print("n | valid | source | seed source | all loops | source | seed source")
    for size, expected in EXPECTED.items():
        result = sweep(size)
        assert result == expected, (size, result)
        print(" | ".join(map(str, (size, *result))))
    print("All three ancestry and cut equivalences passed.")
