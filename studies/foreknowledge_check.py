"""Phase 22. Enumerate consistent histories and test a hidden rewrite.

In the general relation, a trace gives only the information seen by a policy.
An allowed completion can include hidden records. The deterministic rewrite
test additionally assumes the policy can see every protected record.
"""
from itertools import product

FILLINGS = CHOICES = TRACES = range(3)
TARGETS = tuple(product(FILLINGS, repeat=len(CHOICES)))
OBSERVATIONS = tuple(product(TRACES, repeat=len(FILLINGS)))
POLICIES = tuple(product(CHOICES, repeat=len(TRACES)))


def check_relations():
    # A pair belongs to the relation if at least one completion is allowed.
    pairs = tuple(product(TRACES, CHOICES))
    total = each_choice = full_row = universal = mismatch = 0
    for bits in product((False, True), repeat=len(pairs)):
        allowed = {pair for pair, bit in zip(pairs, bits) if bit}
        feasible = [any((v, p[v]) in allowed for v in TRACES) for p in POLICIES]
        covered = all(any((v, c) in allowed for v in TRACES) for c in CHOICES)
        common = any(all((v, c) in allowed for c in CHOICES) for v in TRACES)
        assert all(feasible) == common
        assert not common or covered
        total += 1
        each_choice += covered
        full_row += common
        universal += all(feasible)
        mismatch += covered and not all(feasible)
    assert (total, each_choice, full_row, universal, mismatch) == (512, 343, 169, 169, 174)
    print("Relations, each choice possible, full row, all policies feasible, choice only:",
          total, each_choice, full_row, universal, mismatch)


def histories(target, observe, policy):
    # Search final filling and decision together, without simulating a rewrite.
    return [(f, c) for f, c in product(FILLINGS, CHOICES)
            if target[c] == f and policy[observe[f]] == c]


def check_rewrites():
    counts = [0] * 4
    universal = retained_all = mismatch = 0
    retained = unique_lost = multiple_kept = 0
    for target, observe in product(TARGETS, OBSERVATIONS):
        solutions = [histories(target, observe, p) for p in POLICIES]
        for rows in solutions:
            counts[len(rows)] += 1

        # Is some consistent history possible for every policy?
        traces = {observe[target[c]] for c in CHOICES}
        assert all(solutions) == (len(traces) == 1)
        assert all(solutions) == all(len(rows) == 1 for rows in solutions)
        universal += all(solutions)

        for b in FILLINGS:
            before = observe[b]
            preserves = []
            for p, rows in zip(POLICIES, solutions):
                kept = [(f, c) for f, c in rows if observe[f] == before]
                decision = p[before]
                rewrite = target[decision]
                assert bool(kept) == (observe[rewrite] == before)
                if kept:
                    assert kept == [(rewrite, decision)]
                preserves.append(bool(kept))
                retained += bool(kept)
                unique_lost += len(rows) == 1 and not kept
                multiple_kept += len(rows) > 1 and bool(kept)

            assert all(preserves) == (traces == {before})
            if all(preserves):
                assert all(len(rows) == 1 for rows in solutions)
            retained_all += all(preserves)
            mismatch += all(solutions) and not all(preserves)

    assert counts == [2880, 13959, 2808, 36]
    assert (retained, unique_lost, multiple_kept) == (32805, 16740, 7668)
    assert (universal, retained_all, mismatch) == (261, 567, 216)
    print("Table triples with 0, 1, 2, 3 consistent fillings:", *counts)
    print("Adding initial filling, retained trace, unique but lost, multiple but retained:",
          retained, unique_lost, multiple_kept)
    print("Target and observation pairs consistent for every policy:", universal)
    print("Adding initial filling, every policy retains trace, universal but loses trace:",
          retained_all, mismatch)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_relations()
    check_rewrites()
