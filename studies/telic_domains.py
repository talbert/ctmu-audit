"""Exhaustive seedless domain test on three codes.

An operation has rows indexed by operators and columns indexed by inputs.
Count operations, identifying simultaneous renamings of both inputs and
the output. The empty domain is always exact and excluded throughout.
"""
from collections import Counter
from itertools import combinations, permutations, product

X = (0, 1, 2)
FULL = frozenset(X)
DOMAINS = tuple(frozenset(d) for n in (1, 2, 3) for d in combinations(X, n))
RENAMINGS = tuple(permutations(X))


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def image(op, domain):
    return {op[a][b] for a in domain for b in domain}


def exact_domains(op):
    return tuple(d for d in DOMAINS if image(op, d) == d)


def generates(op, x):
    # Keep old values when testing closure. The singleton is a hypothetical
    # starting set for this test, never an extra seed in the exact equation.
    reached = {x}
    while True:
        more = reached | image(op, reached)
        if more == reached:
            return reached == FULL
        reached = more


def canonical(op):
    # p maps new labels to old labels. Translate each result back by p^-1.
    return min(tuple(tuple(p.index(op[a][b]) for b in p) for a in p)
               for p in RENAMINGS)


def commutes(op):
    return all(op[a][b] == op[b][a] for a, b in combinations(X, 2))


def enumerate_operations():
    counts = Counter()
    classes = Counter()
    sizes = Counter()
    classes_by_count = Counter()
    commutative_full = Counter()
    for op in product(product(X, repeat=3), repeat=3):
        ds = exact_domains(op)
        check(bool(ds), True, "nonempty exact domain exists")
        check(ds == (FULL,), all(generates(op, x) for x in X), "singleton criterion")
        if len(ds) == 1:
            category = f"sole domain of size {len(ds[0])}"
        else:
            category = "multiple including X" if FULL in ds else "multiple excluding X"
        counts[category] += 1
        sizes[len(ds)] += 1
        representative = op == canonical(op)
        if representative:
            classes[category] += 1
            classes_by_count[len(ds)] += 1
        if ds == (FULL,) and commutes(op):
            commutative_full.update(labeled=1, classes=int(representative))

    check([sizes[k] for k in range(1, 8)], [4461, 7050, 4830, 2090, 948, 240, 64],
          "labeled counts by number of domains")
    check([classes_by_count[k] for k in range(1, 8)], [750, 1188, 814, 357, 163, 42, 16],
          "classes by number of domains")
    check((sum(counts.values()), sum(classes.values())), (3**9, 3330), "operations")
    check(commutative_full, Counter(labeled=108, classes=20), "commutative with X alone")
    print("Nonempty exact domains for 19683 operations / 3330 classes.")
    for label, expected in (
        ("sole domain of size 1", (189, 32)),
        ("sole domain of size 2", (384, 64)),
        ("sole domain of size 3", (3888, 654)),
        ("multiple including X", (14262, 2420)),
        ("multiple excluding X", (960, 160)),
    ):
        result = counts[label], classes[label]
        check(result, expected, label)
        print(f"{label}: {result[0]} / {result[1]}")
    print("Singleton criterion verified. Of those with X alone, 108 / 20 commute.")


def examples():
    # TelicGeneration.lean, with (s, u, v) represented by (0, 1, 2).
    small = ((0, 0, 0), (2, 0, 0), (1, 0, 0))
    expanded = ((1, 0, 0), *small[1:])
    check(exact_domains(small), (frozenset({0}), FULL), "original evaluator")
    check(exact_domains(expanded), (FULL,), "replacement evaluator")
    both = tuple(d for d in DOMAINS if image(small, d) | image(expanded, d) == d)
    check(both, (FULL,), "union of production relations")

    # Both diagonals cycle 0 -> 1 -> 2 -> 0. Change only (0,1).
    f = ((1, 0, 2), (0, 2, 1), (2, 1, 0))
    g = ((1, 1, 2), *f[1:])
    for op in (f, g):
        check(exact_domains(op), (FULL,), "unique full domain")
        for lines in (op, tuple(zip(*op))):
            check(len(set(lines)), 3, "distinct rows and columns")
            check(all(len(set(line)) > 1 for line in lines), True, "both inputs matter")
    changed = [(a, b) for a, b in product(X, repeat=2) if f[a][b] != g[a][b]]
    check(changed, [(0, 1)], "one changed entry")
    check((commutes(f), commutes(g)), (True, False), "order test")
    check(canonical(f) != canonical(g), True, "inequivalent operations")
    print("One changed entry preserves X alone and breaks commutativity.")


def joint_test():
    """Which evaluators agree on every fixed-input test in Rivals?"""
    a = ((1, 1, 2), (0, 2, 0), (1, 0, 0))
    b = ((2, 1, 2), *a[1:])
    target = ((0, 1, 1), (1, 0, 0), (0, 0, 0))
    matches = []
    pairs = tuple(product(X, repeat=2))
    for op in product(product(X, repeat=3), repeat=3):
        keep = tuple(tuple(int(op[i][j] == j) for j in X) for i in X)
        if keep != target:
            continue
        matches.append(op)
        profile = {(i, j): (keep[i][j], keep[j][i], sum(keep[i])) for i, j in pairs}
        check([p for p in pairs if profile[p] == (1, 1, 2)], [(0, 1)], "dominance")
        # The diagonal cannot give a perfect match even for a single code.
        check(all(op[i][i] != i for i in X), True, "no singleton solution")
    check((len(matches), len({canonical(op) for op in matches})), (64, 64),
          "same fixed-input matrix, no equivalent copies")
    full = [op for op in matches if exact_domains(op) == (FULL,)]
    check(a in full and b in full, True, "Lean witnesses")
    check([(i, j) for i, j in pairs if a[i][j] != b[i][j]], [(0, 0)], "one alteration")
    check(Counter(op[0][0] for op in full), Counter({1: 14, 2: 22}), "self-application")
    active = [op for op in full if all(len(set(lines)) == 3 and
              all(len(set(line)) > 1 for line in lines) for lines in (op, tuple(zip(*op))))]
    check(Counter(op[0][0] for op in active), Counter({1: 14, 2: 14}), "active codes")
    check(a in active and b in active, True, "both active")
    check(any(commutes(op) for op in full), False, "commutative rivals")
    check(any(all(op[op[i][j]][k] == op[i][op[j][k]]
                  for i, j, k in product(X, repeat=3)) for op in full),
          False, "associative rivals")
    cycles = [op for op in matches if {op[i][i] for i in X} == FULL]
    check(set(cycles) <= set(full), True, "diagonal cycles suffice")
    check(Counter(op[0][0] for op in cycles), Counter({1: 8, 2: 8}), "cyclic diagonal")
    # All nine diagonal and off-diagonal tests are shared. Also recording
    # the actual diagonal outputs still leaves eight rivals per cycle.
    check(Counter(tuple(op[i][i] for i in X) for op in cycles),
          Counter({(1, 2, 0): 8, (2, 0, 1): 8}), "same exact diagonal")
    print("Rivals: 64 distinct operations match all nine tests, 36 force X.")
    print("Distinct, nonconstant rows and columns: 28. Commutative: 0. Associative: 0.")
    print("Winning law applied to itself gives state 1 vs 2: 14/22. Cyclic diagonals: 8/8.")


if __name__ == "__main__":
    enumerate_operations()
    examples()
    joint_test()
