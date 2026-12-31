"""Phase 18. Exhaustive Boolean tests for feedback and missing information.

The two tests use separate spaces. The supplemental bit S records a
distinction in the second test. No interpretation as a mind is assumed.
"""
from itertools import combinations, product


def bits(n):
    return product((0, 1), repeat=n)


def feedback():
    rows = list(bits(2))
    # Observations for no input, x, z and the pair, in that order.
    views = [[0] * 4, [x for x, z in rows], [z for x, z in rows], range(4)]
    counts = [0] * 4
    both_needed = 0
    for target in bits(4):
        solves = []
        for i, view in enumerate(views):
            responses = [rule for rule in bits(len(set(view)))
                         if tuple(rule[v] for v in view) == target]
            separates = all(view[a] != view[b] for a, b in combinations(range(4), 2)
                            if target[a] != target[b])
            # Each possible observation occurs, so an exact rule is unique.
            assert len(responses) == int(separates), (target, view)
            solves.append(bool(responses))
            counts[i] += len(responses)
        both_needed += solves[3] and not (solves[1] or solves[2])
    assert counts == [2, 4, 4, 16] and both_needed == 10
    print("Exact response among 16 action tables (neither, x, z, both):", *counts)
    print("Tables requiring both inputs:", both_needed)


def deficits():
    rows = list(bits(3))  # P, T and supplemental input S
    indices = range(len(rows))
    joint_only = gaps = pairs = weak = strong = 0
    inactive_weak = inactive_strong = 0
    for outcome in bits(8):
        def fixes(i, columns):
            return all(outcome[i] == outcome[j] for j in indices
                       if all(rows[i][c] == rows[j][c] for c in columns))

        gap = {i for i in indices if not fixes(i, (0, 1))}
        gaps += len(gap)
        joint_only += sum(i not in gap and not fixes(i, (0,)) and not fixes(i, (1,))
                          for i in indices)
        conflicts = [(i, j) for i, j in combinations(indices, 2)
                     if rows[i][:2] == rows[j][:2] and outcome[i] != outcome[j]]
        assert gap == {i for edge in conflicts for i in edge}
        for active in bits(8):
            pairs += 1
            either = all(active[i] or active[j] for i, j in conflicts)
            # Each row chooses its own inputs. If inactive, it must still
            # distinguish its outcome from those of active alternatives.
            own = all(fixes(i, (0, 1, 2) if active[i] else (0, 1)) for i in indices)
            assert own == all(active[i] for i in gap)
            assert not own or either
            weak += either
            strong += own
            if 0 in gap and not active[0]:
                inactive_weak += either
                inactive_strong += own

    assert (joint_only, gaps) == (576, 1024)
    # For each P,T pair there are two constant outcomes allowing all four
    # activity patterns and two split outcomes allowing three or one.
    assert (pairs, weak, strong) == (256**2, 14**4, 10**4)
    assert (inactive_weak, inactive_strong) == (2 * 14**3, 0)
    print("Among 2048 (outcome table, row) cases, P,T jointly but neither alone:", joint_only)
    print("Rows with a joint gap:", gaps)
    print("(Outcome table, active subset) pairs, weak, strong:", pairs, weak, strong)
    print("Joint gap at inactive row (0,0,0), weak and strong:", inactive_weak, inactive_strong)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    feedback()
    deficits()
