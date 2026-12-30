"""Independent finite checks of Adequacy.lean and Support.lean (Python 3).

Each unit in the first count is one unrestricted binary adequacy relation
on three items. The whole is the designated item 2 in every relation.
Each unit in the second count is a prerequisite graph paired with two
ordered question tables. The empty bundle answers neither question.
The counts are exhaustive in these domains. They give no probabilities.
"""
from collections import Counter
from itertools import product


ITEMS = range(3)
WHOLE = 2


def check(observed, expected, label):
    if observed != expected:
        raise AssertionError(f"{label}: observed {observed}, expected {expected}")


def selector_check():
    # Nine independently permitted or forbidden (ground, target) pairs.
    possible_pairs = list(product(ITEMS, repeat=2))
    functions = list(product(ITEMS, repeat=3))
    counts = Counter()
    for mask in range(1 << len(possible_pairs)):
        pairs = {p for k, p in enumerate(possible_pairs) if mask & (1 << k)}
        # E is the triple of outputs for inputs 0, 1, 2.
        sound = [E for E in functions if all((E[x], x) in pairs for x in ITEMS)]
        stable = [E for E in sound if all(E[E[x]] == E[x] for x in ITEMS)]
        grounds = {x: {g for g in ITEMS if (g, x) in pairs} for x in ITEMS}
        total = all(grounds.values())
        actual = {E[WHOLE] for E in sound}
        check(actual, grounds[WHOLE] if total else set(), ("selection", mask))
        # A fixed output must itself be self-adequate. If E(2) differs
        # from 2, every target needs a self-adequate option other than 2.
        usable = {x: {g for g in grounds[x] if (g, g) in pairs} for x in ITEMS}
        exact = {g for g in usable[WHOLE]
                 if all(usable[x] if g == WHOLE else usable[x] - {WHOLE}
                        for x in ITEMS)}
        idempotent_range = {E[WHOLE] for E in stable}
        check(idempotent_range, exact, ("idempotent selection", mask))
        transitive = all((g, x) in pairs for g, h in pairs
                         for k, x in pairs if h == k)
        simplified_fails = bool(stable) and idempotent_range != usable[WHOLE]
        if transitive:
            check(simplified_fails, False, ("transitivity", mask))
        counts.update(relations=1, sound=bool(sound), stable=bool(stable),
                      exceptions=simplified_fails)
    check(counts, Counter(relations=512, sound=343, stable=256, exceptions=16),
          "three-item relations")
    print("512 relations on three items, 27 functions per relation.")
    print("343 admit a sound selector. 256 admit a sound idempotent selector.")
    print("Among those 256, dropping transitivity breaks the simpler range test in 16.")


def support_check():
    # A resource set is one of the eight subsets of {0,1,2}. A question
    # table specifies the collection of sets that can settle that question.
    bundles = [frozenset(i for i in ITEMS if mask & (1 << i)) for mask in range(8)]
    full = bundles[-1]
    tables = []
    for flags in product((False, True), repeat=7):
        yes = {b for b, on in zip(bundles[1:], flags) if on}
        if all(c in yes for b in yes for c in bundles if b <= c):
            tables.append(yes)
    check(len(tables), 19, "monotone one-question tables")
    # Six directed edges, without loops. Each account already contains
    # its own members, so adding loops cannot change prerequisite closure.
    possible_edges = [(i, j) for i in ITEMS for j in ITEMS if i != j]
    counts = Counter()
    for flags in product((False, True), repeat=6):
        edges = {e for e, on in zip(possible_edges, flags) if on}
        closed = {b for b in bundles if all(i not in b or j in b for i, j in edges)}
        # Compute the largest bundle avoiding each i by a union, independently
        # of reachability. Compare with deleting dependents to a fixed point.
        avoid = {}
        for i in ITEMS:
            avoid[i] = frozenset().union(*(b for b in closed if i not in b))
            removed = {i}
            while True:
                enlarged = removed | {p for p, q in edges if q in removed}
                if enlarged == removed:
                    break
                removed = enlarged
            check(full - removed, avoid[i], ("prerequisite deletion", flags, i))
        for first, second in product(tables, repeat=2):
            enough = first & second
            adequate = closed & enough
            all_fail = all(b not in enough for b in avoid.values())
            check(adequate == {full}, full in enough and all_fail,
                  ("uniqueness", flags, first, second))
            counts["none" if not adequate else "whole" if adequate == {full}
                   else "proper"] += 1
    check(counts, Counter(none=2368, whole=13508, proper=7228), "three-resource cases")
    print("23,104 cases = 64 directed graphs on three resources x 19 x 19 question tables.")
    print("2,368 lack an account. 13,508 force the whole. 7,228 allow a proper account.")


if __name__ == "__main__":
    selector_check()
    support_check()
