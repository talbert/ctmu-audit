"""Independent CTMU C2/C3 checks. Run python challenge.py with z3-solver.

These are finite tests of explicit reconstructions. SAT witnesses disprove the
corresponding universal entailments. UNSAT refers only to the specified bounds.
"""
from itertools import product
import platform
import z3 as z


def matrix(name, rows, cols):
    return [[z.Bool(f"{name}{i}_{j}") for j in cols] for i in rows]


def paths(edge):
    """Nonempty directed paths via the Floyd-Warshall recurrence."""
    reach = edge
    nodes = range(len(edge))
    for k in nodes:
        reach = [[z.Or(reach[i][j], z.And(reach[i][k], reach[k][j]))
                  for j in nodes] for i in nodes]
    return reach


def model_for(*constraints):
    solver = z.Solver()
    solver.add(*constraints)
    status = solver.check()
    if status == z.unknown:
        raise RuntimeError(solver.reason_unknown())
    return solver.model() if status == z.sat else None


def test(name, premises, target, expected_negative=True):
    """Check consistency, target and its negation independently."""
    p = z.And(*premises)
    base = model_for(p)
    positive = model_for(p, target)
    negative = model_for(p, z.Not(target))
    if base is None or positive is None or (negative is not None) != expected_negative:
        raise RuntimeError(f"Unexpected result in {name}")
    print(f"{name:58} sat  sat  {'sat' if negative is not None else 'unsat'}")


def c2(determined):
    # Three internal ground candidates, including a network, plus an excluded
    # description. Four essential, meaningful questions. At least one answer
    # and one genuine transfer opportunity. Every link need not be a reduction.
    G, Q, T = range(4), range(4), range(2)
    inside = [True, True, True, False]
    affects = z.Bools("aff0 aff1 aff2 aff3")
    classify = matrix("class", T, G)
    defines = matrix("def", G, G)
    represents = matrix("rep", G, Q)
    answer = matrix("answer", G, Q)
    link = matrix("link", Q, Q)
    given = [affects[0], answer[0][0], link[0][1]]
    stable = z.And([classify[t][g] == inside[g] for t in T for g in G])
    causal = z.And([z.Implies(affects[g], inside[g]) for g in G])
    reference = z.And([z.Implies(answer[g][q], inside[g]) for g in G for q in Q])
    mutual = z.And(
        z.And([z.Implies(defines[g][h], z.And(inside[g], inside[h]))
               for g in G for h in G]),
        z.And([z.Or([z.And(defines[g][h], defines[h][g]) for h in G if h != g])
               for g in G if inside[g]]))
    represented = z.And([z.Or([represents[g][q] for g in G if inside[g]]) for q in Q])
    compose = z.And([z.Implies(z.And(answer[g][p], link[p][q]), answer[g][q])
                     for g in G for p in Q for q in Q])
    answered = [z.Or([answer[g][q] for g in G]) for q in Q]
    no_gaps = z.And(answered)
    reach = paths(link)
    covered = z.And([z.Or([z.And(answered[p], z.Or(p == q, reach[p][q]))
                           for p in Q]) for q in Q])
    common = given + [stable, causal, reference, mutual, represented]
    test("C2  shared premises -> composition", common, compose)
    test("C2  shared + composition -> no gaps", common + [compose], no_gaps)
    test("C2  shared + coverage -> no gaps", common + [covered], no_gaps)
    test("C2  shared + composition + coverage -> no gaps",
         common + [compose, covered], no_gaps, False)
    test("C2  composition + coverage alone -> no gaps",
         [compose, covered], no_gaps, False)
    test("C2  no gaps -> coverage", [no_gaps], covered, False)

    # Fix a concrete countermodel. Each internal ground is credited with
    # every answer determined by the common information in dynamics().
    a = {(g, q) for g in G for q in Q if inside[g] and determined[q]}
    links = {(0, 1), (2, 3), (3, 2)}
    witness = [answer[g][q] == ((g, q) in a) for g in G for q in Q]
    witness += [link[p][q] == ((p, q) in links) for p in Q for q in Q]
    witness += [defines[g][h] == (g < 3 and h < 3 and g != h) for g in G for h in G]
    witness += [represents[g][q] == (g == min(q, 2)) for g in G for q in Q]
    if model_for(*common, compose, z.Not(no_gaps), *witness) is None:
        raise RuntimeError("C2 witness rejected")
    print("    Witness: all internal grounds answer 0 and 1. Links 0->1, 2<->3.")

    # An alternative sufficient condition. A seed has been justified directly.
    # Each unseeded question has a distinct predecessor. Each such step is
    # licensed and decreases a well-founded rank when followed backwards.
    seed = z.Bools("seed0 seed1 seed2 seed3")
    pred = matrix("pred", Q, Q)
    rank = z.Ints("rank0 rank1 rank2 rank3")
    bridges = {
        "verified seeds": z.And([z.Implies(seed[q], answered[q]) for q in Q]),
        "progress": z.And([z.Or(seed[q], *[pred[p][q] for p in Q if p != q]) for q in Q]),
        "licensed steps": z.And([z.Implies(pred[p][q], link[p][q]) for p in Q for q in Q]),
        "rank": z.And([z.Implies(pred[p][q], rank[p] < rank[q]) for p in Q for q in Q]),
        "composition": compose,
    }
    for drop in [None, *bridges]:
        premises = common + [seed[0]] + [v for k, v in bridges.items() if k != drop]
        label = "all" if drop is None else "omit " + drop
        test("C2  grounded derivations (" + label + ") -> no gaps",
             premises, no_gaps, expected_negative=drop is not None)


def dynamics():
    # Truth tables are indexed 00, 01, 10, 11. Both outputs in each update
    # really depend on both inputs. The number of steps to the unique fixed
    # point is invariant under renaming the states.
    states = list(product((0, 1), repeat=2))
    maps = {
        "A": lambda x, y: (x or (1-y), 1-(x or y)),
        "B": lambda x, y: (x or y, 1-(x or y)),
    }
    outcomes = []
    for name, update in maps.items():
        table = {s: update(*s) for s in states}
        for i, j in product(range(2), repeat=2):
            if not any(a[i] != b[i] and a[1-i] == b[1-i] and table[a][j] != table[b][j]
                       for a in states for b in states):
                raise RuntimeError("Missing dependency")
        fixed = [s for s in states if table[s] == s]
        if fixed != [(1, 0)]:
            raise RuntimeError("Wrong fixed points")
        times = []
        for s in states:
            for k in range(len(states)):
                if s == (1, 0):
                    times.append(k)
                    break
                s = table[s]
            else:
                raise RuntimeError("Not globally attracting")
        if max(times) != {"A": 3, "B": 2}[name]:
            raise RuntimeError("Unexpected distance")
        print(f"    {name}: fixed 10. Times from 00, 01, 10, 11 = {times}.")
        outcomes.append((fixed[0], fixed[0][0], name, max(times)))
    # Questions about (0) stable pair, (1) first coordinate, (2) actual
    # law and (3) maximum settling time. Within this pair, a complete answer
    # from the common data is a value invariant across both alternatives.
    determined = [len(set(values)) == 1 for values in zip(*outcomes)]
    if determined != [True, True, False, False]:
        raise RuntimeError("Unexpected common consequences")
    return determined


def c3():
    # r[y][x] means y supports x. Until acyclicity is added this is a
    # dependency relation, not necessarily a strict order.
    N = range(3)
    r = matrix("support", N, N)
    self_explains = z.Bools("self0 self1 self2")
    reach = paths(r)
    supported = [z.Or([r[y][x] for y in N]) for x in N]
    progress = z.And([z.Or(self_explains[x], supported[x]) for x in N])
    acyclic = z.And([z.Not(reach[x][x]) for x in N])
    endpoint_rule = z.And([z.Implies(z.Not(supported[x]), self_explains[x]) for x in N])
    rooted = z.Or([z.And(self_explains[x], z.Not(supported[x])) for x in N])
    distinct = z.And([z.Not(r[x][x]) for x in N])
    reaches_self = z.And([z.Or([z.And(self_explains[y], z.Or(x == y, reach[y][x]))
                               for y in N]) for x in N])
    test("C3  progress -> all endpoints self-explain", [progress], endpoint_rule, False)
    test("C3  progress + distinct -> some self-explainer",
         [progress, distinct], z.Or(self_explains))
    cycle = [r[y][x] == (y == (x+1) % 3) for y in N for x in N]
    if model_for(progress, distinct, *cycle, z.Not(z.Or(self_explains))) is None:
        raise RuntimeError("C3 cycle rejected")
    print("    Witness: a three-cycle with no self-explanatory label.")
    test("C3  progress + acyclic -> self-explaining endpoint",
         [progress, acyclic], rooted, False)
    test("C3  acyclic -> self-explaining endpoint", [acyclic], rooted)
    test("C3  progress + acyclic -> all reach a self-explainer",
         [progress, acyclic], reaches_self, False)
    # If every node receives support, some strongly connected set is closed
    # to outside input. Every member then has an internal supporter.
    def closed_group(x):
        same = [z.Or(i == x, z.And(reach[i][x], reach[x][i])) for i in N]
        return z.And([z.Implies(z.And(same[i], r[j][i]), same[j]) for i in N for j in N])
    test("C3  all supported -> a closed supporting component",
         [z.And(supported), distinct], z.Or([closed_group(x) for x in N]), False)
    # Endomap on {0 = part, 1 = whole}. Idempotence alone need not fix 1.
    e0, e1 = z.Bools("E0 E1")
    idem = z.And(z.If(e0, e1, e0) == e0, z.If(e1, e1, e0) == e1)
    test("C3  internal idempotent endomap -> whole fixed", [idem], e1)


if __name__ == "__main__":
    print("Python", platform.python_version(), "Z3", z.get_version_string())
    print(f"{'Test':58} base +    -")
    c2(dynamics())
    c3()
