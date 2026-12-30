"""Phase 12. Structural tests on applications, independent of telic_domains.py.

An operation t is a tuple of three rows. f_a(x) = t[a][x], d(a) = t[a][a].
Explore each restriction separately unless an intersection is explicit.
C, D, N and their intersections are exploratory sensitivity checks.
"""
from itertools import combinations, product

X = (0, 1, 2)
PAIRS = tuple(product(X, repeat=2))
DOMAINS = tuple(frozenset(s) for k in (1, 2, 3) for s in combinations(X, k))
TARGET = ({1, 2}, {0}, set())  # Inputs preserved by each row in phase 11.
A = ((1, 1, 2), (0, 2, 0), (1, 0, 0))
B = ((2, 1, 2), *A[1:])


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def exact(t):
    return [s for s in DOMAINS if {t[i][j] for i in s for j in s} == s]


def fixed_inputs(t):
    return tuple({x for x in X if f[x] == x} for f in t)


def compose(f, g):
    return tuple(f[x] for x in g)


def diagonal(t):
    return tuple(t[i][i] for i in X)


def tests(t):
    columns = tuple(zip(*t))
    d = diagonal(t)
    squares = tuple(compose(f, f) for f in t)
    idem = sum(squares[i] == t[i] for i in X)
    distinct = len(set(t)) == 3
    separates = len(set(columns)) == 3
    # Each input separately distinguishes operators (C). Self-application
    # separately distinguishes codes (D). Each action uses its input (N).
    c = all(len(set(g)) == 3 for g in columns)
    diag = len(set(d)) == 3
    n = all(len(set(f)) > 1 for f in t)
    active = distinct and separates and n and all(len(set(g)) > 1 for g in columns)
    return {
        "All": True,
        "Distinct rows": distinct,
        "Distinct columns": separates,
        "Active lines": active,
        "Injective rows": all(len(set(f)) == 3 for f in t),
        "Left identity": X in t,
        "Right identity": X in columns,
        "Two-sided identity": any(t[i] == X == columns[i] for i in X),
        "Fixed code d(0) = 0": d[0] == 0,
        "Some d(x) = x": any(d[i] == i for i in X),
        "All d(x) = x": d == X,
        "Idempotent d": compose(d, d) == d,
        "Some idempotent row": idem > 0,
        "One idempotent row": idem == 1,
        "Two idempotent rows": idem == 2,
        "All rows idempotent": idem == 3,
        "Row squares coded": all(f in t for f in squares),
        "Coded by d(a)": all(squares[a] == t[d[a]] for a in X),
        "All composites coded": all(compose(f, g) in t for f in t for g in t),
        "Coded by a*b": all(compose(t[a], t[b]) == t[t[a][b]] for a, b in PAIRS),
        "Column squares coded": all(compose(g, g) in columns for g in columns),
        "C": c, "D": diag, "N": n,
        "CD": c and diag, "CN": c and n, "DN": diag and n, "CDN": c and diag and n,
    }


# First two columns count labeled tables in the entire space. F means
# agreement with all nine preservation tests. R = F and only X exact among
# nonempty domains. R1 and R2 split R by t[0][0]. The last two columns
# count only tables in R with the indicated exact three-cycle diagonal.
EXPECTED = {
    #                         All    X   F   R  R1  R2 120 201
    "All":                   (19683, 3888, 64, 36, 14, 22, 8, 8),
    "Distinct rows":         (17550, 3550, 64, 36, 14, 22, 8, 8),
    "Distinct columns":      (17550, 3550, 56, 32, 14, 18, 8, 6),
    "Active lines":          ( 8868, 1922, 44, 28, 14, 14, 8, 4),
    "Injective rows":        (  216,  52,  0,  0,  0,  0, 0, 0),
    "Left identity":         ( 2107,   0,  0,  0,  0,  0, 0, 0),
    "Right identity":        ( 2107,   0,  0,  0,  0,  0, 0, 0),
    "Two-sided identity":    (  243,   0,  0,  0,  0,  0, 0, 0),
    "Fixed code d(0) = 0":   ( 6561,   0,  0,  0,  0,  0, 0, 0),
    "Some d(x) = x":         (13851,   0,  0,  0,  0,  0, 0, 0),
    "All d(x) = x":          (  729,   0,  0,  0,  0,  0, 0, 0),
    "Idempotent d":          ( 7290,   0,  0,  0,  0,  0, 0, 0),
    "Some idempotent row":   (14770, 1816, 64, 36, 14, 22, 8, 8),
    "One idempotent row":    ( 8670, 1488, 48, 30, 14, 16, 8, 4),
    "Two idempotent rows":   ( 5100, 312, 16,  6,  0,  6, 0, 4),
    "All rows idempotent":   ( 1000,  16,  0,  0,  0,  0, 0, 0),
    "Row squares coded":     ( 2002,  70,  2,  1,  0,  1, 0, 1),
    "Coded by d(a)":         (  519,   0,  0,  0,  0,  0, 0, 0),
    "All composites coded":  (  796,   2,  0,  0,  0,  0, 0, 0),
    "Coded by a*b":          (  113,   0,  0,  0,  0,  0, 0, 0),
    "Column squares coded":  ( 2002,  70,  1,  1,  0,  1, 0, 0),
    "C":                     (  216,  52,  8,  6,  2,  4, 1, 1),
    "D":                     ( 4374, 1458, 16, 16,  8,  8, 8, 8),
    "N":                     (13824, 2896, 48, 30, 14, 16, 8, 4),
    "CD":                    (   48,  16,  2,  2,  1,  1, 1, 1),
    "CN":                    (  156,  38,  6,  5,  2,  3, 1, 0),
    "DN":                    ( 3072, 1024, 12, 12,  8,  4, 8, 4),
    "CDN":                   (   24,   8,  1,  1,  1,  0, 1, 0),
}


def search():
    counts = {k: [0]*8 for k in EXPECTED}
    matches = set()
    rivals = set()
    closed = set()
    for t in product(product(X, repeat=3), repeat=3):
        unique = exact(t) == [frozenset(X)]
        agrees = fixed_inputs(t) == TARGET
        rival = unique and agrees
        flags = tests(t)
        check(flags.keys(), EXPECTED.keys(), "test inventory")
        if agrees:
            matches.add(t)
            # Different preservation totals force every renaming between
            # matching tables to preserve each of the three labels.
            check(tuple(map(len, fixed_inputs(t))), (2, 1, 0), "rigid labels")
            check(flags["N"], flags["One idempotent row"], "equivalence under F")
        if rival:
            rivals.add(t)
        if unique and flags["All composites coded"]:
            closed.add(t)
        bins = (True, unique, agrees, rival,
                rival and t[0][0] == 1, rival and t[0][0] == 2,
                rival and diagonal(t) == (1, 2, 0), rival and diagonal(t) == (2, 0, 1))
        indices = [i for i, included in enumerate(bins) if included]
        for key, holds in flags.items():
            if holds:
                for i in indices:
                    counts[key][i] += 1

    print("X = full set is the sole nonempty exact domain. F = preservation data. R = X and F.")
    print("R1/R2 split R by 0*0. 120/201 restrict R by diagonal. A/B flags follow.")
    print("C = injective columns, D = injective diagonal, N = no constant row.")
    print("Test                     All     X    F    R   R1   R2  120  201   A B")
    flags_a, flags_b = tests(A), tests(B)
    for key, tally in counts.items():
        check(tuple(tally), EXPECTED[key], key)
        print(f"{key:22} {tally[0]:5} {tally[1]:5}", *(f"{k:4}" for k in tally[2:]),
              " ", int(flags_a[key]), int(flags_b[key]))
    return matches, rivals, closed


def examples(matches, rivals, closed):
    def passing(tables, test):
        return {t for t in tables if tests(t)[test]}

    # Each of the two cycle families still admits a one-entry alteration.
    check({A, B} <= passing(rivals, "Active lines"), True, "phase 11 pair")
    other = ((2, 1, 2), (0, 0, 1), (1, 0, 1))
    for t in (A, other):
        u = (*t[:2], (t[2][0], 2, t[2][2]))
        check({t, u} <= passing(rivals, "Active lines"), True, "active pair")
        check(t != u and diagonal(t) == diagonal(u), True, "fixed diagonal")

    # Coding a square need not identify that code with the diagonal.
    square = ((2, 1, 2), (0, 0, 0), (1, 2, 1))
    proper = ((1, 1, 2), (0, 0, 0), (2, 2, 1))
    check(passing(matches, "Row squares coded"), {square, proper}, "two before X")
    check(frozenset({0, 1}) in exact(proper), True, "proper domain")
    check(passing(rivals, "Row squares coded"), {square}, "square selection")
    check(tuple(square.index(compose(f, f)) for f in square), (0, 1, 0), "codes")
    column = ((2, 1, 2), (0, 2, 0), (1, 0, 1))
    check(passing(matches, "Column squares coded"), {column}, "column selection")

    contrast = ((1, 1, 2), (0, 2, 1), (2, 0, 0))
    check(passing(rivals, "CD"), {contrast, square}, "exploratory pair")
    check(passing(matches, "CDN"), {contrast}, "exploratory intersection")
    print("Row squares select 212/000/121. Column squares select 212/020/101.")
    print("C + D leaves 112/021/200 and 212/000/121. N keeps the first.")

    # Positive controls outside F. Maximum has unit 0 and many exact sets.
    join = tuple(tuple(max(i, j) for j in X) for i in X)
    for test in ("Two-sided identity", "All d(x) = x", "Idempotent d",
                 "All rows idempotent", "Coded by d(a)", "Coded by a*b"):
        check(tests(join)[test], True, test)
    check(len(exact(join)), 7, "every nonempty subset")
    retracts = ((1, 1, 2), (0, 2, 2), (0, 1, 0))
    check(exact(retracts), [frozenset(X)], "retractions force X")
    check(tests(retracts)["All rows idempotent"], True, "idempotent actions")
    check(tests(retracts)["Active lines"], True, "retractions active")
    check(closed, {((1,)*3, (2,)*3, (0,)*3), ((2,)*3, (0,)*3, (1,)*3)},
          "sole-full operations closed under row composition")
    print("Controls outside F: maximum, active retractions, two constant-row cycles.")


if __name__ == "__main__":
    examples(*search())
