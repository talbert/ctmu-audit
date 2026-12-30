"""Independent Phase 11 checks. Standard library only.

Scores in the first experiment cover even unavailable histories, as in
TelicEquilibrium.lean. Counts describe labelled input tables. Later
experiments use partial laws defined only on the menu.
"""
from collections import Counter
from itertools import combinations, permutations, product


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def premise_tests():
    """All two-context, two-history binary-score problems with inhabited menus."""
    bits = (0, 1)
    menus = ((0,), (1,), bits)
    binary_maps = tuple(product(bits, repeat=2))
    runs = Counter()
    for low, high in product(menus, repeat=2):
        # Only c < d and k < h can violate the two comparison hypotheses.
        crossing = 1 in low and 0 in high
        exchange = not crossing or (0 in low and 1 in high)
        for u, v in product(binary_maps, repeat=2):
            gains = not crossing or v[1] - v[0] >= u[1] - u[0]
            lo = [x for x in low if all(u[x] >= u[y] for y in low)]
            hi = [x for x in high if all(v[x] >= v[y] for y in high)]
            for r in binary_maps:
                ordered = r[0] <= r[1]
                hypotheses = exchange, gains, ordered
                fixed = {c for c, winners in enumerate((lo, hi))
                         if any(r[x] == c for x in winners)}
                runs[hypotheses, len(fixed)] += 1
                if all(hypotheses):
                    require(fixed, "existence")
                    # n = 1. One round suffices for the two extreme selectors.
                    require(r[min(lo)] == min(fixed) and r[max(hi)] == max(fixed),
                            "extreme responses must bound all fixed contexts")
    require(sum(runs.values()) == 576, "all binary problems")
    print("Binary tables by number of equilibrium contexts (0, 1, 2):")
    for label, flags, expected in (
        ("All hypotheses", (1, 1, 1), (0, 224, 49)),
        ("Fails only crossing feasibility", (0, 1, 1), (13, 86, 0)),
        ("Fails only increasing differences", (1, 0, 1), (1, 14, 0)),
        ("Fails only ordered regeneration", (1, 1, 0), (25, 62, 4)),
    ):
        tally = tuple(runs[flags, k] for k in range(3))
        require(tally == expected, label)
        print(f"{label}: {tally}")

    # One empty menu suffices. The second has a unique winner returning
    # the first context under identity regeneration. No crossing is possible.
    sparse = ((), (0,))
    require(not any(h == c for c in bits for h in sparse[c]), "one empty menu")


X = (0, 1, 2)


def partial_rows():
    """Enumerate a ranking and a transition dictionary without padding."""
    for n in (2, 3):
        for menu in combinations(X, n):
            for ranked in permutations(menu):
                for image in product(menu, repeat=n):
                    yield ranked, dict(zip(menu, image))


def stationary_test(rows):
    for h in X:
        cases = Counter()
        for ranked, law in rows:
            stationary = [x for x in ranked if law[x] == x]
            post = h == ranked[0] and h in stationary
            pre = stationary[:1] == [h]
            cases[post, pre] += 1
            if all(ranked.index(law[x]) <= ranked.index(x) for x in ranked):
                require(post == pre, "improving law")
        require(cases == {(True, True): 22, (False, True): 22, (False, False): 142},
                "stationarity before versus after optimization")
    print("Per history, 22/186 rows pass both tests. 22 more pass only if filtered first.")


def shared_order(rows):
    """Each menu inherits one strict history order. Vary menus and local laws."""
    for order in permutations(X):
        pools = [[] for _ in X]
        for ranked, law in rows:
            if ranked != tuple(x for x in order if x in law):
                continue
            if any(order.index(law[x]) > order.index(x) or law[law[x]] != ranked[0]
                   for x in ranked):
                continue
            for h in ranked:
                pools[h].append(law)

        tally = Counter()
        for laws in product(*pools):
            # Holding the row fixed, h must be best and stationary.
            eq = {h for h, law in enumerate(laws)
                  if h == min(law, key=order.index) and law[h] == h}
            tally[len(eq)] += 1
            # A second reading compares all self-consistent pairs globally.
            require(order[0] in eq, "global best is an equilibrium")
            require(min(eq, key=order.index) == order[0], "global comparison")
            if all(order[0] in law for law in laws):
                require(eq == {order[0]}, "top available everywhere")
        require(tally == {1: 48, 2: 16}, "shared order")
    print("Each of 6 shared strict orders: 48 tables with one equilibrium, 16 with two.")
    print("Comparing across equilibria gives one best history in every table.")


def same_winner():
    """Two generators yield the same unique winner under all comparison premises."""
    short = {0: 0, 1: 0}
    direct = {0: 0, 1: 0, 2: 0}
    staged = {0: 0, 1: 0, 2: 1}
    a, b = (short, direct, staged), (short, staged, direct)
    # Context indices use the history order and regeneration is identity.
    # Identical scores across rows make every score difference constant.
    score = (2, 1, 0)
    for table in (a, b):
        for c, law in enumerate(table):
            require(c in law, "self-feasibility")
            require(all(score[law[x]] >= score[x] and law[law[x]] == 0 for x in law),
                    "held law improves and converges")
            for other in table[c:]:
                require(all(k in law and h in other for h in law for k in other if k <= h),
                        "crossing feasibility")
        eq = [h for h, law in enumerate(table)
              if h == max(law, key=score.__getitem__) and law[h] == h]
        require(eq == [0], "one equilibrium")
    require(a[0] == b[0] and a[1][2] == 0 and b[1][2] == 1, "counterfactual probe")
    require([p for p in permutations(X) if tuple(score[i] for i in p) == score] == [X],
            "only identity preserves the common order")
    print("Rival generators: same unique equilibrium 0, held law at row 1 maps 2 to 0 vs 1.")


if __name__ == "__main__":
    premise_tests()
    sample = list(partial_rows())
    stationary_test(sample)
    shared_order(sample)
    same_winner()
