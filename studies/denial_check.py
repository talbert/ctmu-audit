"""Phase 15. The audit supplies channel counts, response laws and speech conditions."""
from collections import Counter
from itertools import product

COUNTS = (0, 1, 2)
PAIRS = set(product(COUNTS, repeat=2))
ACTIVE = {(ell, u) for ell, u in PAIRS if ell > 0 and u > 0}
ACTUAL, DORMANT = (1, 1), (0, 0)
MIXED = PAIRS - ACTIVE - {DORMANT}


def solutions(f, g):
    """Solve both equations directly, then eliminate each variable in turn."""
    joint = {(ell, u) for ell, u in PAIRS if ell == f[u] and u == g[ell]}
    from_l = {(ell, g[ell]) for ell in COUNTS if f[g[ell]] == ell}
    from_u = {(f[u], u) for u in COUNTS if g[f[u]] == u}
    assert joint == from_l == from_u
    assert (DORMANT not in joint) == (f[0] != 0 or g[0] != 0)
    # To exclude either coordinate being zero, test both round trips at zero.
    assert (joint <= ACTIVE) == (f[g[0]] != 0 and g[f[0]] != 0)
    return joint


def controls():
    identity = COUNTS
    reverse = tuple(2 - x for x in COUNTS)
    diagonal = solutions(identity, identity)
    assert diagonal == {DORMANT, ACTUAL, (2, 2)}
    assert solutions(identity, reverse) == {ACTUAL}
    # Reversing both responses excludes (0,0) yet allows one inactive role.
    assert solutions(reverse, reverse) == {(0, 2), ACTUAL, (2, 0)}

    # Each response individually allows a single active role. Taken
    # together they force coordination but leave joint activity open.
    respond = (0, 1, 0)
    left = {(l, u) for l, u in PAIRS if l == respond[u]}
    right = {(l, u) for l, u in PAIRS if u == respond[l]}
    assert left & MIXED == {(0, 2)} and right & MIXED == {(2, 0)}
    coordinated = solutions(respond, respond)
    assert coordinated == left & right == {DORMANT, ACTUAL}
    assert coordinated.isdisjoint(MIXED)
    # An active speaker may describe any pair, even a non-solution.
    tokens = set(product(coordinated & ACTIVE, PAIRS))
    true_claims = {(here, about) for here, about in tokens if about not in MIXED}
    assert all(here in ACTIVE for here, _ in true_claims)
    assert (ACTUAL, DORMANT) in true_claims
    denials = {(here, about) for here, about in tokens if about in coordinated - ACTIVE}
    assert denials == {(ACTUAL, DORMANT)}
    print("Only the two response constraints together force coordination. "
          "They leave (0,0) and (1,1) possible.")
    print("Copying in both directions allows (0,0), (1,1) and (2,2). "
          "Reversing only G leaves (1,1) as the unique solution.")


def sweep():
    functions = tuple(product(COUNTS, repeat=3))
    checked = 0
    counts = Counter()
    strata = {2: Counter(), 3: Counter()}
    for f, g in product(functions, repeat=2):
        joint = solutions(f, g)
        checked += 1
        if ACTUAL not in joint:
            continue
        # Observing a denial D filters the solutions to possible speakers.
        speakers = joint & ACTIVE
        assert DORMANT not in joint or joint.isdisjoint(MIXED)
        for minimum, sub in strata.items():
            if min(len(set(f)), len(set(g))) >= minimum:
                sub["eligible"] += 1
                sub["all active"] += speakers == joint
                sub["unique"] += joint == {ACTUAL}
                sub["alternative given D"] += len(speakers) > 1
        counts["admit actual"] += 1
        counts["dormant"] += DORMANT in joint
        counts["mixed"] += bool(joint & MIXED)
        counts["all active"] += speakers == joint
        counts["unique"] += joint == {ACTUAL}
        counts["alternative given D"] += len(speakers) > 1

    assert not solutions(COUNTS, (1, 2, 0))  # No fixed point.
    assert checked == 729
    assert counts == {
        "admit actual": 81, "dormant": 9, "mixed": 17,
        "all active": 55, "unique": 47, "alternative given D": 9,
    }
    assert strata[2] == {"eligible": 64, "all active": 38, "unique": 30, "alternative given D": 9}
    assert strata[3] == {"eligible": 4, "all active": 2, "unique": 2, "alternative given D": 1}
    print(f"Direct and round-trip solutions agree for {checked} law pairs. "
          f"{counts['admit actual']} admit (1,1).")
    print(f"Among these, {counts['dormant']} admit (0,0), "
          f"{counts['mixed']} admit exactly one role active, "
          f"{counts['all active']} force both active.")
    print(f"{counts['unique']} force (1,1). "
          f"{counts['alternative given D']} still allow another active pair given D.")
    for n, name in [(2, "nonconstant"), (3, "bijective")]:
        sub = strata[n]
        print(f"Both maps {name} and (1,1) allowed: {sub['eligible']} pairs, "
              f"{sub['all active']} force both active, {sub['unique']} force (1,1), "
              f"{sub['alternative given D']} allow another active pair given D.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    controls()
    sweep()
