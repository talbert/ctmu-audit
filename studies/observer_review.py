"""Phase 13. Independently synthesize and replay bounded decision trees.

One run per candidate, with a known start and no resets or role changes.
The reader may compare each new state with one or both of the last two
actual states. It sees only the match bits. Future actions and permitted
tests may depend on every answer so far.
"""

from collections import defaultdict
from functools import cache
from itertools import product

X = range(3)
SUBSETS = [set(x for x in X if mask & (1 << x)) for mask in range(1, 8)]


def family():
    """Exhaust the 3^9 flat tables in row-major order."""
    for t in product(X, repeat=9):
        if {k for k in range(9) if t[k] == k % 3} != {1, 2, 3}:
            continue
        exact = [s for s in SUBSETS if {t[3*a+x] for a in s for x in s} == s]
        if exact == [set(X)]:
            yield t


def synthesize(tables, start, whole, budget, menu):
    """Return an adaptive tree or None if no tree of this depth works.

    Worlds compatible with the observed history carry a table number, the
    preceding state (initially absent) and the current state. A single
    action and comparison choice have to work across all these worlds.
    Each possible signal needs its own successful continuation. Permit
    steps with a single response since the hidden state can still move.
    """
    labels = tuple(range(len(tables))) if whole else tuple(t[0] for t in tables)

    width = max(map(len, menu))

    @cache
    def solve(worlds, left):
        answers = {labels[i] for i, _, _ in worlds}
        if len(answers) == 1:
            return answers.pop()
        # Each lag supplies at most one bit at each depth. The absent
        # first lag-2 result is known ahead of time and adds no branch.
        if len(answers) > 2 ** (left * width):
            return None
        for a, lags in product(X, menu):
            partition = defaultdict(list)
            for i, old, x in worlds:
                y = tables[i][3*a+x]
                bits = (y == x, None if old is None else y == old)
                signal = tuple(bits[k-1] for k in lags)
                partition[signal].append((i, x, y))
            children = {}
            for signal, branch in partition.items():
                child = solve(tuple(branch), left-1)
                if child is None:
                    break
                children[signal] = child
            else:
                return a, lags, children
        return None

    root = tuple((i, None, start) for i in range(len(tables)))
    tree = solve(root, budget)
    solve.cache_clear()
    return tree


def replay(tree, t, start):
    """Run a single flat table and compare to the actual state history."""
    history = [start]
    while isinstance(tree, tuple):
        a, lags, children = tree
        history.append(t[a*3:(a+1)*3][history[-1]])
        observed = tuple(history[-1] == history[-1-k] if len(history) > k
                         else None for k in lags)
        tree = children[observed]
    return tree, len(history)-1


def verify_depths(tables, start, name, menu, target_limit, whole_limit):
    for whole, depth in ((False, target_limit), (True, whole_limit)):
        # Feasibility is monotone since a strategy may end early.
        assert synthesize(tables, start, whole, depth-1, menu) is None
        tree = synthesize(tables, start, whole, depth, menu)
        assert tree is not None
        lengths = []
        for i, t in enumerate(tables):
            answer, length = replay(tree, t, start)
            assert answer == (i if whole else t[0])
            lengths.append(length)
        assert max(lengths) == depth
    print(f"Start {start}, {name}: optimal worst-case depths {target_limit} "
          f"for entry (0,0), {whole_limit} for the table. Replayed on {len(tables)} tables.")


def fixed_decides(tables, start, word, both):
    """Does one preset word separate all opposite answers, in a single run?"""
    results = {}
    for t in tables:
        old, x = None, start
        transcript = []
        for a in word:
            y = t[3*a+x]
            # Here the missing second bit is coded False for every candidate.
            transcript.append((x == y, old == y) if both else old == y)
            old, x = x, y
        if results.setdefault(tuple(transcript), t[0]) != t[0]:
            return False
    return True


def check_fixed(tables, start, both, digits):
    # Any shorter successful word could be extended with arbitrary actions.
    assert fixed_decides(tables, start, tuple(map(int, digits)), both)
    assert not any(fixed_decides(tables, start, word, both)
                   for word in product(X, repeat=len(digits)-1))
    name = "both bits" if both else "two-back only"
    print(f"Start {start}, {name}: a shortest fixed word for entry (0,0) is {digits}.")


def symmetry(tables):
    # A state-only swap fixes start 0 and exchanges starts 1 and 2.
    # If u[a,swap(x)] = swap(t[a,x]), any common action history gives
    # pointwise swapped trajectories, preserving ALL within-run equalities.
    # This is not a simultaneous renaming of actions and states.
    swap = (0, 2, 1)
    pairs = []
    for t in tables:
        u = tuple(swap[t[3*a+swap[x]]] for a in X for x in X)
        if t < u and u in tables:
            assert t[0] == 1 and u[0] == 2
            assert all(u[3*a+swap[x]] == swap[t[3*a+x]] for a in X for x in X)
            pairs.append((t, u))
    assert len(pairs) == 10
    print("10 state-swap pairs block recovery from 0 or an unnamed nonzero "
          "start even with all within-run equality comparisons.")


if __name__ == "__main__":
    candidates = tuple(family())
    assert len(candidates) == 36 and sum(t[0] == 1 for t in candidates) == 14
    symmetry(candidates)
    # Each menu entry gives the lag(s) requested BEFORE taking a step.
    for seed in (1, 2):
        verify_depths(candidates, seed, "both bits", ((1, 2),), 5, 9)
        verify_depths(candidates, seed, "one chosen bit", ((1,), (2,)), 5, 9)
        verify_depths(candidates, seed, "two-back only", ((2,),), 5, 10 if seed == 1 else 9)
        check_fixed(candidates, seed, True, "1102020" if seed == 1 else "102020")
        check_fixed(candidates, seed, False, "2021102" if seed == 1 else "2210020")

    # E (phase 12) requires distinct codes to have unequal reciprocal outputs.
    # It restricts the candidate list without adding a sensor.
    reciprocal = tuple(t for t in candidates
                       if all(t[3*a+x] != t[3*x+a] for a in X for x in range(a)))
    assert len(reciprocal) == 16 and sum(t[0] == 1 for t in reciprocal) == 5
    verify_depths(reciprocal, 0, "E, two-back only", ((2,),), 6, 7)
