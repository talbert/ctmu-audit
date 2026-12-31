"""Contrasts at a fixed background. Every three-bit history has a score or is infeasible."""
from itertools import combinations, product


STATES = range(8)
SINGLE = (1, 2, 4)
PROPER = range(1, 7)
BLOCKS = range(1, 8)
OFF = {b: 7 ^ b for b in BLOCKS}
# Changing only inside b may change any nonempty subset of its bits.
RIVALS = {(x, b): tuple(y for y in STATES if y != x and (x ^ y) & OFF[b] == 0)
          for x in STATES for b in BLOCKS}


def verdict(score, admitted):
    # Compare individual scores against every feasible alternative in the block.
    # Independently test whether projecting away that block loses distinctions.
    strict = {}
    for b in BLOCKS:
        strict[b] = all(score[x] > score[y] for x in admitted
                        for y in RIVALS[x, b] if score[y] >= 0)
        assert strict[b] == (len({x & OFF[b] for x in admitted}) == len(admitted))
    one = len(admitted) == 1
    single = all(strict[b] for b in SINGLE)
    proper = all(strict[b] for b in PROPER)
    assert strict[7] == one
    assert proper == (one or (len(admitted) == 2 and admitted[0] ^ admitted[1] == 7))
    return one, single, proper


def exchanges(score, best, single):
    # Swap one differing bit between two optima. When both hybrids are feasible,
    # strictness means the preferred bit value reverses with the outside context.
    feasible = closed = True
    for x, y in combinations(best, 2):
        for b in SINGLE:
            if (x ^ y) & b:
                xx, yy = x ^ b, y ^ b
                both = score[xx] >= 0 and score[yy] >= 0
                if single and both:
                    assert score[x] > score[xx] and score[y] > score[yy]
                feasible &= both
                closed &= xx in best and yy in best
    return feasible, closed


def check():
    menus = unique = local = joint = full_joint = 0
    tied = feasible = optimal = relaxed = relaxed_gaps = 0
    for score in product(range(-1, 3), repeat=8):
        top = max(score)
        if top < 0:
            continue
        menus += 1
        best = tuple(x for x in STATES if score[x] == top)
        one, single, proper = verdict(score, best)
        unique += one
        local += single
        joint += proper
        # With all eight feasible, each proper block has a genuine rival.
        full_joint += proper and not one and min(score) >= 0
        if not one:
            tied += 1
            possible, retained = exchanges(score, best, single)
            feasible += single and possible
            optimal += single and retained
            assert not (single and retained)
        # Admission within one of the best score is upward closed among feasible histories.
        near = tuple(x for x in STATES if score[x] >= max(0, top - 1))
        _, near_single, near_proper = verdict(score, near)
        assert not near_single or single
        assert not near_proper or proper
        relaxed += near_proper and len(near) > 1
        relaxed_gaps += near_proper and len(near) > len(best)

    assert (menus, unique, tied, local, joint) == (65535, 18528, 47007, 33636, 21704)
    assert (full_joint, feasible, optimal, relaxed, relaxed_gaps) == (260, 4774, 0, 784, 520)
    print("Menus, unique optimum, multiple optima:", menus, unique, tied)
    print("Strict on all singletons, all proper blocks:", local, joint)
    print("Ties strict on every proper block with all histories feasible:", full_joint)
    print("Strict singleton ties retaining feasibility, optimality of all swaps:", feasible, optimal)
    print("Within one, strict on all proper blocks. Multiple admitted, enlarged:", relaxed, relaxed_gaps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
