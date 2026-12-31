"""Phase 21. Compare readable questions and indistinguishability on four histories."""
from itertools import combinations, product

HISTORIES = range(4)


def subsets(items):
    for size in range(len(items) + 1):
        for subset in combinations(items, size):
            yield frozenset(subset)


QUESTIONS = frozenset(subsets(HISTORIES))


def readable(view):
    # Each choice of which observed values mean "yes" gives a subset of histories.
    return frozenset(frozenset(i for i in HISTORIES if view[i] in yes)
                     for yes in subsets(set(view)))


def confused(view):
    return {(i, j) for i, j in product(HISTORIES, repeat=2) if view[i] == view[j]}


def paths(edges):
    # A path may switch between local observers at each step.
    reachable = set(edges)
    for k in HISTORIES:
        reachable |= {(i, j) for i, j in product(HISTORIES, repeat=2)
                      if (i, k) in reachable and (k, j) in reachable}
    return reachable


def invariant(edges):
    return {q for q in QUESTIONS if all((i in q) == (j in q) for i, j in edges)}


def check():
    # Name each block by its first history, removing duplicates from relabeling.
    views = {tuple(v.index(label) for label in v)
             for v in product(HISTORIES, repeat=4)}
    assert len(views) == 15 and len(QUESTIONS) == 16
    answers = {v: readable(v) for v in views}
    edges = {v: confused(v) for v in views}
    for v in views:
        assert answers[v] == invariant(edges[v])

    total = transparent = restricted = exact = extra = 0
    for left, right in product(views, repeat=2):
        joint = readable(tuple(zip(left, right)))
        common = answers[left] & answers[right]
        joint_edges = edges[left] & edges[right]
        common_edges = paths(edges[left] | edges[right])
        assert joint == invariant(joint_edges)
        assert common == invariant(common_edges)
        assert (common == joint) == (left == right)
        for whole in views:
            total += 1
            global_answers = answers[whole]
            for local in (left, right):
                assert (answers[local] <= global_answers) == (edges[whole] <= edges[local])
                assert (answers[local] < global_answers) == (edges[whole] < edges[local])
            sees_both = answers[left] <= global_answers and answers[right] <= global_answers
            assert sees_both == (joint <= global_answers) == (edges[whole] <= joint_edges)
            recoverable = global_answers <= joint
            assert recoverable == (joint_edges <= edges[whole])
            if sees_both:
                transparent += 1
                if answers[left] < global_answers and answers[right] < global_answers:
                    restricted += 1
                    if recoverable:
                        assert global_answers == joint
                        exact += 1
                    else:
                        assert joint < global_answers
                        extra += 1

    assert (total, transparent, restricted, exact, extra) == (3375, 404, 299, 120, 179)
    print("Ordered triples, transparent, both locals strictly restricted:",
          total, transparent, restricted)
    print("Of those restricted, joint recovers whole, whole has extra information:",
          exact, extra)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
