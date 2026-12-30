"""Phase 13. Local instruments, repeat comparisons and mutual events.

No depth cutoffs. Pair search stops at a conflicting record or when every
reachable pair of configurations with matching records has been exhausted.
The separate experiment below compiles a controller for an unknown table.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from identity_probes import X, L, R, PAIRS, family, reciprocal

ALL = family()
E = tuple(t for t in ALL if reciprocal(t))


def pairs(t, u, actions, start, advance, measure, history=False):
    """Shortest distinguishing word, or None. On an equal start, initial
    readings are equal. For complete recall, keep a partial matching between
    state values in these two runs, including the initial pair. A new match
    with just one of two previously matched values breaks equivalence.
    """
    queue = deque([(start, start, frozenset(), ())])
    visited = set()
    while queue:
        p, q, seen, word = queue.popleft()
        key = (p, q, seen)
        if key in visited:
            continue
        visited.add(key)
        if history:
            seen = seen | {(p[0], q[0])}
        for a in actions:
            r, s = advance(t, p, a), advance(u, q, a)
            if (measure(p, r) != measure(q, s) or
                    any((r[0] == i) != (s[0] == j) for i, j in seen)):
                return word + (a,)
            queue.append((r, s, seen, word + (a,)))
    return None


def controlled(t, u, start, display=None, recent=False, earlier=False,
               history=False, actions=X):
    def advance(v, p, a):
        return v[a][p[0]], p[0] if earlier else None

    def measure(p, r):
        return (r[0] if display == 'all' else r[0] == display,
                recent and r[0] == p[0], earlier and r[0] == p[1])

    return pairs(t, u, actions, (start, None), advance, measure, history)


def mutual(t, u, start, instrument):
    def advance(v, p, _):
        x, y = p
        return v[y][x], v[x][y]

    def measure(p, r):
        if instrument == 'local':
            return r[0]
        if instrument == 'joint':
            return r
        if instrument == 'local change':
            return r[0] != p[0]
        if instrument == 'both changes':
            return r[0] != p[0], r[1] != p[1]
        assert instrument == 'local repeats'
        return None

    return pairs(t, u, (None,), start, advance, measure, instrument == 'local repeats')


def partition(tables, starts, search, **kw):
    """Two tables agree iff every word agrees from each allowed start."""
    classes = []
    for t in tables:
        for g in classes:
            if all(search(g[0], t, x, **kw) is None for x in starts):
                g.append(t)
                break
        else:
            classes.append([t])
    return classes


def counts(groups):
    return len(groups), sum(len({v[0][0] for v in g}) > 1 for g in groups)


def profile(tables, name, search, domains, options, expected):
    results = [counts(partition(tables, starts, search, **options)) for starts in domains]
    assert results == expected, (name, results)
    print(f"{name:20s}", *[f"{n}/{m}" for n, m in results])


def local_profiles():
    print("Local. Classes/mixed from 0, 1, 2 and the collection of all three starts.")
    base = [(24, 10)] + [(33, 1)] * 3
    complete = [(36, 0)] * 4
    delayed = [(26, 10)] + [(36, 0)] * 3
    for d, expected, plus in (
            (None, [(1, 1)] * 4, base), (0, base, base),
            (1, [(33, 0)] * 4, complete), (2, complete, complete),
            ('all', complete, complete)):
        for recent, want in ((False, expected), (True, plus)):
            label = f"read {d}" + (" + change" if recent else "")
            profile(ALL, label, controlled, [(0,), (1,), (2,), X],
                    dict(display=d, recent=recent), want)
    for options in (dict(earlier=True), dict(recent=True, earlier=True), dict(history=True)):
        profile(ALL, '+'.join(options), controlled, [(0,), (1,), (2,), X], options, delayed)
    groups = partition(ALL, (0,), controlled, history=True)
    assert Counter(map(len, groups)) == {1: 16, 2: 10}
    for g in groups:
        if len(g) == 2:
            t, u = g
            perm = (0, 2, 1)
            assert all(perm[t[a][x]] == u[a][perm[x]] for a, x in PAIRS)
    profile(E, "E and change", controlled, [(0,), (1,), (2,), X], dict(recent=True), [(15, 1)]*4)
    profile(E, "E and two-back", controlled, [(0,), (1,), (2,), X], dict(earlier=True), [(16, 0)]*4)
    assert controlled(L, R, 0, earlier=True) == (0, 2, 2)
    assert all(controlled(L, R, x, recent=True) is None for x in X)
    # Check every reduced menu. Identifiability may rely on an operator
    # even when the disputed cell itself involves a different operator.
    for size in (1, 2):
        for menu in combinations(X, size):
            result = [counts(partition(ALL, (x,), controlled, history=True, actions=menu))
                      for x in X]
            assert all(mixed > 0 for _, mixed in result)
            # Even knowing E and collecting separate runs at every start
            # leaves an ambiguity when any one action is missing.
            assert counts(partition(E, X, controlled, history=True, actions=menu))[1] > 0
            print(f"All repeats, actions {menu}: {result}")


def mutual_profiles():
    print("Mutual. Classes/mixed from (0,0), all unequal starts, all ordered starts.")
    domains = [[(0, 0)], [(i, j) for i, j in PAIRS if i != j], PAIRS]
    for tables, n, off, changed, repeats in (
            (ALL, 36, (20, 5), (5, 5), (25, 7)),
            (E, 16, (3, 3), (3, 3), (8, 5))):
        for view in ('local', 'joint', 'local change', 'both changes', 'local repeats'):
            if 'change' in view:
                want = [(1, 1), changed, changed]
            elif view == 'local repeats':
                want = [(3, 2), off, repeats]
            else:
                want = [(5, 0), off, (n, 0)]
            profile(tables, f"{n} {view}", mutual, domains, dict(instrument=view), want)
    for x, y in PAIRS:
        assert (mutual(L, R, (x, y), 'joint') is None) == (x != y)
        assert mutual(L, R, (x, y), 'both changes') is None
        assert (mutual(L, R, (x, y), 'local repeats') is None) == (x != y)


def minimum(tables, seed, whole, both):
    """Bottom-up check independent of observer_review.synthesize. Generate
    the reachable information sets, then mark sets solvable in d actions
    from those already solvable in d-1. Both bits grant the most access
    in the comparison menu and give a lower bound for either one alone.
    """
    start = tuple((i, None, seed) for i in range(len(tables)))
    todo, graph, won = [start], {}, set()
    while todo:
        info = todo.pop()
        if info in graph or info in won:
            continue
        if len(info) == 1 or (not whole and len({tables[i][0][0] for i, _, _ in info}) == 1):
            won.add(info)
            continue
        graph[info] = choices = []
        for a in X:
            outcomes = defaultdict(list)
            for i, prior, x in info:
                y = tables[i][a][x]
                outcomes[(both and x == y, prior == y)].append((i, x, y))
            branches = tuple(map(tuple, outcomes.values()))
            choices.append(branches)
            todo.extend(branches)
    depth = 0
    while start not in won:
        added = {k for k, opts in graph.items()
                 if any(all(out in won for out in opt) for opt in opts)}
        if not added:
            return None
        depth += 1
        won.update(added)
        for k in added:
            del graph[k]
    return depth


def check_depths():
    # The strongest menu supplies lower bounds for every weaker menu.
    # The independent top-down search also verifies each restricted menu.
    for seed in X:
        result = [minimum(ALL, seed, whole, True) for whole in (False, True)]
        assert result == ([None, None] if seed == 0 else [5, 9])
        print(f"Bottom-up depths from {seed}, both: {result}")
    for both in (False, True):
        assert [minimum(E, 0, whole, both) for whole in (False, True)] == [6, 7]
    print("Bottom-up depths with E, start 0, two-back alone or both: [6, 7]")


def controller(start):
    """A finite program. Each instruction is (action, yes, no), results
    are integers. The first action has no reading. On ignored readings
    both branches lead to the same instruction. See ObserverMemory.lean.
    """
    assert start in (1, 2)
    other = 3 - start
    last = (0, other, start)
    hit = (2, (2, last, last), (0, start, other))
    read = (1, 2, 1)
    test = (0, read, read)
    miss = (1, 2, test) if start == 1 else (1, test, 2)
    second = (1, hit, miss)
    return 1, second, second


def execute(t, s):
    """Closed loop. Only the comparator accesses the previous value.
    The controller never selects a row by reading the current state.
    """
    old, x, program, n = None, s, controller(s), 0
    while isinstance(program, tuple):
        a, yes, no = program
        y = t[a][x]
        program = yes if y == old else no
        old, x, n = x, y, n + 1
    return program, n


def check_controller():
    for start in (1, 2):
        costs = Counter()
        for t in ALL:
            answer, n = execute(t, start)
            assert answer == t[0][0] and n <= 5
            costs[n] += 1
        print(f"Controller start {start}. Action count and number of tables: {sorted(costs.items())}")
    # The controller works under weaker assumptions than full generation.
    success = set()
    for i, j, k, l, m, n in product((1, 2), (0, 2), (0, 1), (1, 2), (0, 2), (0, 1)):
        t = ((i, 1, 2), (0, j, k), (l, m, n))
        works = all(execute(t, s)[0] == i for s in (1, 2))
        assert works == ((i, j) != (1, 0) and (j, k, m, n) != (2, 1, 2, 1))
        if works:
            success.add(t)
    assert len(success) == 44 and set(ALL) < success
    print("Controller succeeds from both named nonzero starts for 44/64 tables matching F.")


if __name__ == '__main__':
    assert (len(ALL), len(E)) == (36, 16)
    local_profiles()
    mutual_profiles()
    check_controller()
    check_depths()
