"""Phase 27. Finite relations and infinite behavior of ultimately periodic traces."""
from itertools import product


def relations():
    # Each bit is one object. Start with the empty conjunction (all objects).
    totals = []
    for n in range(1, 5):
        full = (1 << n) - 1
        required = {full ^ (1 << j) for j in range(n)}
        complete = 0
        for rows in product(range(full + 1), repeat=n):
            opposite = sum(1 << j for j, row in enumerate(rows) if not row & (1 << j))
            assert opposite not in rows
            accepted = {full}
            for row in rows:
                accepted |= {a & row for a in accepted}
            all_sets = len(accepted) == full + 1
            assert all_sets == required.issubset(rows)
            complete += all_sets
        totals.append(complete)
    assert totals == [1, 2, 6, 24]
    print("Square relations covering all targets by intersections, sizes 1-4:", totals)


def classify(step, read, start):
    """Follow a finite deterministic machine until the first repeated state."""
    seen = {}
    outputs = []
    state = start
    while state not in seen:
        seen[state] = len(outputs)
        outputs.append(read(state))
        state = step(state)
    recurring = outputs[seen[state]:]
    # Exists N, for all n >= N the output is YES iff every recurrent bit is YES.
    return any(outputs), all(recurring), not any(recurring)


def traces():
    # Four labeled positions. The last jumps to any one of the four.
    # Different encodings can describe the same infinite sequence.
    for bits in product((False, True), repeat=4):
        for loop in range(4):
            def advance(i):
                return i + 1 if i < 3 else loop

            emits, yes, no = classify(advance, bits.__getitem__, 0)
            assert emits == any(bits)
            assert yes == all(bits[loop:]) and no == (not any(bits[loop:]))
            # At stage n the entire earlier prefix is available. Retain
            # an answer to each bounded silence question with cutoff t < n.
            past = []
            answers = {}
            i = 0
            for n in range(9):
                if n:
                    answers[n - 1] = not any(past)
                assert set(answers) == set(range(n))
                # Beyond four, the tail can only repeat previously read bits.
                assert all(ans == (not any(bits[:t + 1])) for t, ans in answers.items())
                past.append(bits[i])
                i = advance(i)

            # Answer YES at zero. At n+1, answer YES iff silent through n.
            # The monitor uses only past bits, never the loop index.
            def revision(state):
                i, heard = state
                return advance(i), heard or bits[i]

            tried, stays_yes, stays_no = classify(
                revision, lambda s: not s[1], (0, False))
            assert stays_yes == (not emits) and stays_no == emits
            # Can the observed trace itself be this monitor's output?
            mismatch, _, _ = classify(
                revision, lambda s: bits[s[0]] != (not s[1]), (0, False))
            yield (emits, yes, no), (tried and emits), None if mismatch else (bits, loop)


def check():
    runs = []
    self_runs = set()
    mistakes = 0
    for run, mistake, fixed in traces():
        runs.append(run)
        mistakes += mistake
        if fixed is not None:
            self_runs.add(fixed)
    # These three loop targets give exactly the same infinite output.
    assert self_runs == {((True, False, False, False), k) for k in (1, 2, 3)}
    silent = sum(not e for e, _, _ in runs)
    yes = sum(y for _, y, _ in runs)
    no = sum(n for _, _, n in runs)
    mixed = len(runs) - yes - no
    assert (len(runs), silent, yes, no, mixed, mistakes) == (64, 4, 15, 15, 34, 60)

    # Pair a subject's output with an answering process. For each diagonal
    # test, only the relevant output property must match, allowing delays.
    accurate = diagonal = stable = stable_diagonal = 0
    for (emits, settles_yes, _), (affirms, answer_yes, answer_no) in product(runs, repeat=2):
        sound = not affirms or not emits
        covers = emits or affirms
        accurate += sound and covers
        if emits == affirms:
            diagonal += 1
            assert not (sound and covers)
        # Question: does the subject fail to settle on YES?
        # Oscillation qualifies for a YES answer, but is no settled answer.
        correct = answer_no if settles_yes else answer_yes
        stable += correct
        if settles_yes == answer_yes:
            stable_diagonal += 1
            assert not correct
    assert (accurate, diagonal, stable, stable_diagonal) == (480, 3616, 960, 2626)
    print("64 encodings. Silent, steady YES, steady NO, oscillating:", silent, yes, no, mixed)
    print("All earlier cutoffs correct at stages 0-8. Delayed monitor converged on all traces.",
          "Encodings with a mistaken provisional YES:", mistakes)
    print("One self-trace, YES then NO forever. Matching encodings:", len(self_runs))
    print("4096 pairs. Exact silence certificates, correct settled answers:", accurate, stable)
    print("Pairs matching emission, matching settled YES:", diagonal, stable_diagonal,
          "| correct under corresponding match: 0, 0")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    relations()
    check()
