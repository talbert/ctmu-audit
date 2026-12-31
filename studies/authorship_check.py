"""Phase 23. Compare two orders of generation using sets of possible pairs.

Fixing an instruction replaces its mechanism, including dependence on the
goal when the goal comes first. Conditioning on the instruction would
instead retain that dependence. Neither operation assigns probabilities.
"""
from itertools import product

INSTRUCTIONS = GOALS = range(3)
READOUTS = tuple(product((False, True), repeat=len(GOALS)))


def generate(first, options, fixed=None):
    """Return pairs in (instruction, goal) order, varying only the free steps."""
    if first == "instruction":
        return {(h, g) for h in (options if fixed is None else [fixed])
                for g in options[h]}
    assert first == "goal"
    return {(h, g) for g in options
            for h in (options[g] if fixed is None else [fixed])}


def check():
    cells = tuple(product(INSTRUCTIONS, GOALS))
    total = rectangular = clamps = functional = varying = 0
    readouts = informative = distinguished = masked = masked_relations = 0
    for mask in range(1, 1 << len(cells)):
        relation = {cell for i, cell in enumerate(cells) if mask & (1 << i)}
        rows, columns = {}, {}
        for h, g in relation:
            rows.setdefault(h, set()).add(g)
            columns.setdefault(g, set()).add(h)
        assert generate("instruction", rows) == generate("goal", columns) == relation
        total += 1

        # Use only supported instructions. Compare generated pairs, then
        # independently test the rectangle criterion on the original cells.
        trials = [(generate("instruction", rows, h), generate("goal", columns, h))
                  for h in rows]
        clamps += len(trials)
        same = all(left == right for left, right in trials)
        assert same == (relation == set(product(rows, columns)))
        rectangular += same
        if all(len(row) == 1 for row in rows.values()):
            functional += 1
            varying += len(columns) > 1
            assert same == (len(columns) == 1)

        any_masked = False
        for veto in READOUTS:
            readouts += 1
            differs = any({veto[g] for _, g in left} != {veto[g] for _, g in right}
                          for left, right in trials)
            values = {veto[g] for g in columns}
            misses = any(all(veto[g] != value for g in row)
                         for value in values for row in rows.values())
            assert differs == misses
            assert not differs or (not same and len(values) == 2)
            informative += len(values) == 2
            distinguished += differs
            if not same and len(values) == 2 and not differs:
                masked += 1
                any_masked = True
        masked_relations += any_masked

    assert (total, rectangular, clamps) == (511, 49, 1344)
    assert (functional, varying) == (63, 42)
    assert (readouts, informative, distinguished) == (4088, 2646, 2268)
    assert (masked, masked_relations) == (252, 90)
    print("Nonempty relations, rectangles, supported instruction trials:",
          total, rectangular, clamps)
    print("Unique goal per supported instruction, of which goal varies:",
          functional, varying)
    print("Relation/readout pairs, nonconstant on support, distinguishing:",
          readouts, informative, distinguished)
    print("Nonconstant readouts masking a goal difference, distinct relations:",
          masked, masked_relations)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
