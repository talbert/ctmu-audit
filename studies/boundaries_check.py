"""Phase 25. Compare finite observations of roles and layered occurrences."""
from itertools import combinations, product

ROLES = range(3)
D = 4


def neighbors(nodes, edges):
    before = {x: set() for x in nodes}
    after = {x: set() for x in before}
    for cause, effect in edges:
        before[effect].add(cause)
        after[cause].add(effect)
    return before, after


def cyclic(before):
    """Repeatedly remove all sources. A nonempty remainder has a cycle."""
    todo = set(before)
    while todo:
        next_set = {x for x in todo if todo & before[x]}
        if next_set == todo:
            return True
        todo = next_set
    return False


def views(network, labels):
    """No test for whether two visits name the same occurrence."""
    prev = labels
    yield prev
    for _ in range(D + 1):
        prev = {x: (label, *(frozenset(prev[y] for y in adj[x]) for adj in network))
                for x, label in labels.items()}
        yield prev


def unroll():
    choices = [s for n in ROLES for s in combinations(ROLES, n + 1)]
    layers = range(-D, D + 1)
    labels = list(product(range(2), repeat=3)) + [tuple(ROLES)]
    cases = 0
    distinct = [0] * (D + 1)
    for causes in product(choices, repeat=3):
        edges = [(y, x) for x in ROLES for y in causes[x]]
        base = neighbors(ROLES, edges)
        lift = neighbors(product(ROLES, layers),
                         [((y, k + 1), (x, k)) for k in layers if k < D for y, x in edges])
        assert cyclic(base[0]) and not cyclic(lift[0])
        for lab in labels:
            cases += 1
            a = views(base, dict(enumerate(lab)))
            b = views(lift, {(x, k): lab[x] for x, k in lift[0]})
            for d in range(D + 1):
                original, model = next(a), next(b)
                assert all(model[x, k] == original[x] for x in ROLES
                           for k in layers if abs(k) + d <= D)
                if lab != tuple(ROLES) and len(set(original.values())) == 3:
                    distinct[d] += 1
            # At depth five the artificial boundary runs out of causes.
            original, model = next(a), next(b)
            assert all(model[x, 0] != original[x] for x in ROLES)
    assert cases == 7**3 * 9
    assert distinct == [0, 1788, 1896, 1896, 1896]
    print("Graphs, binary labelings per graph, additional unique labeling:", cases // 9, 8, 1)
    print("Binary cases separating all three roles at depths 0 through 4:", *distinct)


def finite_return():
    """Two roles causing one another, each with two actual occurrences."""
    cross = list(product((0, 1), (2, 3)))
    graphs = [s for n in range(1, 5) for s in combinations(cross, n)]
    acyclic = covered = complete_cycles = 0
    for forward, backward in product(graphs, repeat=2):
        before, _ = neighbors(range(4), list(forward) + [(b, a) for a, b in backward])
        cycle = cyclic(before)
        acyclic += not cycle
        if all(before.values()):
            covered += 1
            complete_cycles += cycle
    # For acyclicity each pair is absent or oriented just one way.
    # Require both directions between roles and exclude two four-cycles.
    assert acyclic == 3**4 - 2 * 2**4 + 1 - 2 == 48
    assert complete_cycles == covered == 3**4 == 81
    print("Two-way role graphs on four occurrences, acyclic, all copies supplied,",
          "all supplied with a cycle:", len(graphs)**2, acyclic, covered, complete_cycles)


def local_laws():
    """Work from the copy/invert table and prune pairs without suppliers."""
    step = {(0, 0): (1, 1), (0, 1): (1, 0), (1, 0): (1, 0), (1, 1): (0, 1)}
    available = set(step)
    counts = [len(available)]
    while available != {step[p] for p in available}:
        available = {step[p] for p in available}
        counts.append(len(available))
    assert counts == [4, 3, 2, 1] and available == {(1, 0)}
    fixed, = available
    effects = set()
    for source, name in enumerate("LS"):
        other = list(fixed)
        other[source] ^= 1
        for target, desc in enumerate("LS"):
            if step[tuple(other)][target] != fixed[target]:
                effects.add(name + desc)
    assert effects == {"LS", "SL", "SS"}
    print("Local pairs surviving supplier pruning:", *counts,
          "| sensitive links:", *sorted(effects))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    unroll()
    finite_return()
    local_laws()
