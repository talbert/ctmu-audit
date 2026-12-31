"""Phase 14. Exact finite examples. Selector weights and interventions are audit choices."""
from collections import Counter
from fractions import Fraction
from itertools import product

from identity_probes import family

BITS = (0, 1)
FAIR, SKEW = Fraction(1, 2), Fraction(1, 4)
HIDDEN = ((0, 1), (0, 1))  # Rows indexed by local choice, columns by hidden bit.
XOR = ((0, 1), (1, 0))


def records(tree, state, step):
    """A leaf ends the run. An internal node is (action, if_zero, if_one).
    Sum probabilities over hidden paths giving the same visible record.
    """
    if isinstance(tree, int):
        return Counter({(): 1})
    action, *children = tree
    law = Counter()
    for bit, successor, weight in step(action, state):
        assert weight > 0
        for suffix, mass in records(children[bit], successor, step).items():
            law[(bit,) + suffix] += weight * mass
    assert sum(law.values()) == 1
    return law


def binary(table, p, tree, reuse=False):
    """One fixed apparatus. Vary only the local bit. Pr(hidden=1) = p."""
    def step(choice, saved):
        if saved is None:
            for h, weight in enumerate((1-p, p)):
                yield table[choice][h], h if reuse else None, weight
        else:
            yield table[choice][saved], saved, 1
    return records(tree, None, step)


def single(table, p):
    return tuple(binary(table, p, (choice, 0, 0)) for choice in BITS)


def sweep(p):
    rows = tuple(product(BITS, repeat=2))
    global_laws = [single((row, row), p) for row in rows]
    counts = Counter()
    both = 0
    masked = set()
    for t in product(rows, repeat=2):
        left, right = single(t, p)
        up = sum(w for h, w in enumerate((1-p, p)) if t[0][h] < t[1][h])
        down = sum(w for h, w in enumerate((1-p, p)) if t[0][h] > t[1][h])
        assert right[(1,)] - left[(1,)] == up - down
        assert (left != right) == (up != down)
        assert ((left, right) in global_laws) == (left == right)
        if t[0] != t[1]:
            both += any(row[0] != row[1] for row in t)
            if left == right:
                masked.add(t)
        different = left.keys() != right.keys()
        disjoint = left.keys().isdisjoint(right)
        counts[left != right, different, disjoint] += 1
    assert both == 10
    assert masked == ({XOR, XOR[::-1]} if p == FAIR else set())
    assert counts == Counter({
        (False, False, False): 4 + len(masked),
        (True, False, False): 2 - len(masked),
        (True, True, False): 8,
        (True, True, True): 2,
    })
    print(f"P(H=1)={p}. Of 12 locally sensitive tables, {len(masked)} match a global-only "
          f"law at both choices. Across choices, 10 differ in support, 2 are disjoint.")


def repeat():
    # All two-step deterministic plans, including those using the first answer.
    for a, b, c in product(BITS, repeat=3):
        plan = (a, (b, 0, 0), (c, 0, 0))
        for table in (XOR, HIDDEN):
            assert binary(table, FAIR, plan) == dict.fromkeys(product(BITS, repeat=2), FAIR * FAIR)
    plan = (0, (1, 0, 0), (1, 0, 0))
    joint, rival = (binary(t, FAIR, plan, reuse=True) for t in (XOR, HIDDEN))
    assert joint == {(0, 1): FAIR, (1, 0): FAIR}
    assert rival == {(0, 0): FAIR, (1, 1): FAIR}
    assert joint.keys().isdisjoint(rival)
    # A different distribution can retain identical support. If the hidden
    # mix varies with the choice, even this difference can be mimicked.
    low, high = single(XOR, SKEW)
    assert (low[(1,)], high[(1,)]) == (SKEW, 1 - SKEW)
    assert low.keys() == high.keys() == {(0,), (1,)}
    assert single(HIDDEN, SKEW) == (low, low)
    assert single(HIDDEN, 1 - SKEW) == (high, high)
    print("Fresh fair H gives identical laws for all 8 two-step plans. "
          "Reusing H at choices 0 then 1 gives opposite vs equal bits.")
    print("A choice-dependent hidden mix reproduces the skewed XOR marginals.")


def open_outcomes():
    """Fair H. Even after conditioning on H and the local choice, either bit can occur."""
    def step(choice, _):
        for hidden in BITS:
            p = SKEW if choice == hidden else 1-SKEW
            assert 0 < p < 1
            for bit, weight in enumerate((1-p, p)):
                yield bit, None, FAIR * weight

    for a, b, c in product(BITS, repeat=3):
        plan = (a, (b, 0, 0), (c, 0, 0))
        assert records(plan, None, step) == binary(HIDDEN, FAIR, plan)
    print("Conditional probabilities 1/4 and 3/4 also give the same fair records.")


def spin_benchmark():
    """Ideal z measurements, starting in +x. The bit 1 means up."""
    plus_x = (1, 1)  # Unnormalized real amplitudes in the (down, up) basis.
    z_states = ((1, 0), (0, 1))

    def experiment(tree, prepare_again):
        def measure_z(_, state):
            norm_sq = sum(a*a for a in state)
            for bit, amplitude in enumerate(state):
                if amplitude:
                    weight = Fraction(amplitude**2, norm_sq)
                    yield bit, plus_x if prepare_again else z_states[bit], weight
        return records(tree, plus_x, measure_z)

    once = (0, 0, 0)
    twice = (0, once, once)
    assert experiment(once, False) == {(0,): FAIR, (1,): FAIR}
    assert experiment(twice, False) == {(0, 0): FAIR, (1, 1): FAIR}
    assert experiment(twice, True) == dict.fromkeys(product(BITS, repeat=2), FAIR * FAIR)
    # An added local input changes conditional chances only at an open step.
    # A new fair bit is hidden from the observer. The z eigenstate persists
    # after a reading unless the apparatus prepares +x again.
    def extended(choice, previous, reset):
        if previous is not None and not reset:
            yield previous, previous, 1
            return
        for h in BITS:
            p = SKEW if choice == h else 1-SKEW
            for y, w in enumerate((1-p, p)):
                yield y, y, FAIR * w

    for reset in (False, True):
        for a, b, c in product(BITS, repeat=3):
            plan = (a, (b, 0, 0), (c, 0, 0))
            assert records(plan, None, lambda x, y: extended(x, y, reset)) == experiment(twice, reset)
    print("An added hidden influence matches both benchmarks for all 8 two-step plans.")
    print("Ideal z on +x. P(up)=1/2. Immediate z repeat agrees with probability 1, "
          "fresh +x with probability 1/2.")


def deterministic_limit():
    """Phase 13 ObserverMemory.tree, with branches ordered miss then hit."""
    tables = family()
    assert len(tables) == 36
    for start in (1, 2):
        other = 3 - start
        last = (0, start, other)
        hit = (2, (0, other, start), (2, last, last))
        read = (1, 1, 2)
        test = (0, read, read)
        miss = (1, test, 2) if start == 1 else (1, 2, test)
        tree = (1, miss, hit)
        by_answer = {1: set(), 2: set()}
        for t in tables:
            def step(action, state):
                old, now = state
                new = t[action][now]
                yield int(new == old), (now, new), 1

            # The first action has no reading.
            law = records(tree, (start, t[1][start]), step)
            assert len(law) == 1
            record, = law
            branch = tree
            for bit in record:
                branch = branch[1 + bit]
            assert branch == t[0][0] and law[record] == 1
            by_answer[branch].add(record)
        assert by_answer[1].isdisjoint(by_answer[2])
        assert max(map(len, by_answer[1] | by_answer[2])) + 1 == 5
    print("Phase 13 deterministic limit. 36 tables x 2 starts, disjoint records "
          "for opposite answers within five actions.")


if __name__ == "__main__":
    sweep(FAIR)
    sweep(SKEW)
    repeat()
    open_outcomes()
    spin_benchmark()
    deterministic_limit()
