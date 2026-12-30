"""Phase 12. Separate the ability to identify oneself, access to feedback,
and the ability to identify which application table is in use.

All three-code tables below share the Phase 11 matrix. The names of the
codes are fixed by their numbers of preserved inputs (2, 1, 0).
"""
from collections import Counter, defaultdict
from itertools import combinations, product

X = range(3)
PAIRS = tuple(product(X, repeat=2))
K = (1, 0, 0)  # K[x] is the unique operator preserving input x.
L = ((1, 1, 2), (0, 2, 1), (1, 0, 0))
R = ((2, 1, 2), *L[1:])


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: {actual} != {expected}")


def full(t):
    # Characterization from TelicGeneration.Total.only_full_iff.
    for code in range(len(t)):
        seen = {code}
        while True:
            more = seen | {t[a][x] for a in seen for x in seen}
            if more == seen:
                break
            seen = more
        if len(seen) != len(t):
            return False
    return True


def family():
    # For each entry the preservation data leave one or two possibilities.
    options = [(x,) if K[x] == a else tuple(y for y in X if y != x) for a, x in PAIRS]
    tables = [tuple(bits[i:i+3] for i in (0, 3, 6)) for bits in product(*options)]
    check(len(set(tables)), 64, "matrix")
    return tuple(t for t in tables if full(t))


def separated(tables, read, remember):
    # One decoder for the specified set of tables. A table-specific test
    # gets a singleton list. Requiring a common decoder is stronger.
    records = [set(), set()]
    for t in tables:
        for a, x in PAIRS:
            records[a == x].add((a if remember else None, read(t, a, x)))
    return records[0].isdisjoint(records[1])


def coords(t):
    return tuple(t[a][a] for a in range(len(t)))


def report(name, tables, expected):
    tally = (sum(t[0][0] == 1 for t in tables), sum(t[0][0] == 2 for t in tables),
             sum(coords(t) == (1, 2, 0) for t in tables),
             sum(coords(t) == (2, 0, 1) for t in tables))
    check(tally, expected, name)
    print(f"{name}: {len(tables)} {tally}")


def reciprocal(t):
    return all(t[a][x] != t[x][a] for a, x in combinations(range(len(t)), 2))


def recognition(tables):
    def joint(t, a, x):
        return t[a][x], t[x][a]

    def reply(t, a, x):
        y = t[a][x]
        return y, t[x][y]

    print("Counts (target 1, target 2, diagonal 120, diagonal 201).")
    report("Full family", tables, (14, 22, 8, 8))
    for label, read, remember, expected in (
        ("Own output", lambda t, a, x: t[a][x], True, (0, 0, 0, 0)),
        ("Reverse output", lambda t, a, x: t[x][a], True, (2, 4, 1, 1)),
        ("Two outputs with operator", joint, True, (12, 12, 6, 3)),
        ("Two outputs alone", joint, False, (6, 12, 3, 3)),
        ("Test equality of outputs", lambda t, a, x: t[a][x] == t[x][a],
         False, (5, 11, 3, 3)),
        ("Output and reply with operator", reply, True, (14, 22, 8, 8)),
    ):
        keep = [t for t in tables if separated([t], read, remember)]
        report(label, keep, expected)
    check(separated(tables, reply, True), True, "common reply decoder")
    # Recognizing oneself is weaker than identifying an arbitrary input.
    inputs = defaultdict(set)
    for t in tables:
        for a, x in PAIRS:
            inputs[a, reply(t, a, x)].add(x)
    check({k for k, xs in inputs.items() if len(xs) > 1},
          {(1, (0, 1)), (1, (0, 2))}, "other inputs can coincide")
    check(inputs[1, (0, 1)], {0, 2}, "ambiguous reply")
    check(separated(tables, reply, False), False, "operator context needed")
    # An extra feature of x can settle the conclusion by its very definition.
    for name, feature, expected in (
        ("Reciprocal preservation flag", lambda t, a, x: t[x][a] == a, (10, 0, 4, 0)),
        ("Any preserved input flag", lambda t, a, x: x in K, (0, 10, 0, 0)),
        ("Direct preservation flag", lambda t, a, x: t[a][x] == x, (7, 8, 4, 2)),
    ):
        def extra(t, a, x):
            return t[a][x], feature(t, a, x)
        report(name, [t for t in tables if separated([t], extra, True)], expected)
    eq = [t for t in tables if reciprocal(t)]
    check((L in eq, R in eq), (True, True), "Lean witnesses")
    cols = [t for t in tables if all(len(set(col)) == 3 for col in zip(*t))]
    report("Distinct operators on every input + equality", [t for t in cols if reciprocal(t)],
           (0, 3, 0, 1))
    square = [t for t in tables if all(tuple(row[row[x]] for x in X) in t for row in t)]
    check(square, [((2, 1, 2), (0, 0, 0), (1, 2, 1))], "action squares")
    t, = square
    check([tuple(row[row[row[x]]] for x in X) for row in t], list(t), "cubes")
    print("Each row of the square survivor satisfies f^3 = f.")
    return eq


def summarize(tables, colors, resets):
    groups = defaultdict(list)
    for t in tables:
        groups[tuple(colors[t, x] for x in resets)].append(t)
    mixed = [g for g in groups.values() if len({t[0][0] for t in g}) > 1]
    return len(groups), len(mixed), Counter(map(len, groups.values())), mixed


def compositions(tables):
    # Permit a separate type for all nonempty words of actions on X.
    # Each pass composes generators on the left until no new map appears.
    def size(t):
        reached = set(t)
        while True:
            nxt = reached | {tuple(a[b[x]] for x in X) for a in t for b in reached}
            if nxt == reached:
                return len(nxt)
            reached = nxt

    sizes = {t: size(t) for t in tables}
    check((min(sizes.values()), max(sizes.values())), (5, 27), "composition closure")
    check(min(n for t, n in sizes.items() if t[0][0] == 1), 11, "opposing minimum")
    check([t for t, n in sizes.items() if n == 5], [((2, 1, 2), (0, 0, 0), (1, 2, 1))],
          "minimum number of composite actions")
    print("Allowing a separate action type gives 5-27 maps. Minimum for target 1 is 11.")


def feedback(tables, eq):
    # A vertex holds the hidden table and current input. At each step
    # the observer chooses an operator, learns one preservation bit,
    # and can continue with the actual output in the input slot.
    nodes = list(product(tables, X))
    colors = dict.fromkeys(nodes, 0)
    history = []
    for depth in range(1, len(nodes) + 2):
        ids = {}
        nxt = {}
        for t, x in nodes:
            key = tuple((t[a][x] == x, colors[t, t[a][x]]) for a in X)
            nxt[t, x] = ids.setdefault(key, len(ids))
        # Labels are issued in order of first encounter at every depth.
        classes, mixed, sizes, ambiguous = summarize(tables, nxt, X)
        history.append((len(ids), classes, mixed))
        if nxt == colors:
            break
        colors = nxt
    else:
        raise AssertionError("no stable partition")
    check(history, [(2, 1, 1), (5, 15, 7), (28, 33, 1), (61, 33, 1),
                    (69, 33, 1), (69, 33, 1)], "observation refinement")
    check(sizes, Counter({1: 31, 2: 1, 3: 1}), "class sizes")
    check(set((L, R)).issubset(ambiguous[0]), True, "all depths")
    check([summarize(tables, colors, [x])[:2] for x in X],
          [(24, 10), (33, 1), (33, 1)], "fixed start")
    cyclic = [t for t in tables if len(set(coords(t))) == 3]
    check(summarize(cyclic, colors, X)[:2], (14, 0), "cycles")
    check(summarize(eq, colors, X)[:2], (15, 1), "reciprocal subgroup")
    print("Depths 1-6 (vertex classes, table classes, mixed table classes):", history)
    print("Final table classes: 31 singletons, one pair, one triple. Only triple mixed.")
    print("Only reset 0: 24 classes, 10 mixed. Reciprocal subgroup: 15 classes, 1 mixed.")


def two_bits(t):
    return tuple((y == x, t[y][x] == x) for row in t for x, y in enumerate(row))


def role_reuse(tables):
    check(len({two_bits(t) for t in tables}), 36, "preservation plus output reuse")
    for t in tables:
        for a, x in PAIRS:
            y = t[a][x]
            # The first bit tests x, the second tests the unique keeper of x.
            other, = set(X) - {x, K[x]}
            recovered = x if y == x else K[x] if t[y][x] == x else other
            check(recovered, y, "two-bit recovery")
    unknown = [i for i, (a, x) in enumerate(PAIRS) if a != K[x]]
    check(len(unknown), 6, "unfixed outputs")
    check(len({tuple(two_bits(t)[i][1] for i in unknown) for t in tables}),
          len(tables), "six nontrivial questions suffice")
    check(2**5 < len(tables), True, "worst case needs at least six binary questions")
    # On four codes there can be two residual options. Both controls have
    # a unique keeper per input, distinct profiles, and full generation.
    p = ((2, 2, 0, 3), (0, 3, 0, 1), (2, 1, 1, 0), (2, 3, 2, 0))
    q = ((3, 2, 0, 3), *p[1:])
    for t in (p, q):
        check(full(t) and reciprocal(t), True, "four-code controls")
        check([[a for a in range(4) if t[a][x] == x] for x in range(4)],
              [[1], [2], [3], [0]], "four-code keepers")
    check(two_bits(p), two_bits(q), "same two-bit observations")
    check((len(set(coords(p))), len(set(coords(q)))), (4, 3), "no renaming")
    check((p[0][0], q[0][0]), (2, 3), "different outputs")
    print("Reusing output on original input distinguishes 36 of 36 tables.")
    print("Four-code controls have the same two-bit data and distinct diagonals.")


if __name__ == "__main__":
    rivals = family()
    equality = recognition(rivals)
    compositions(rivals)
    feedback(rivals, equality)
    role_reuse(rivals)
