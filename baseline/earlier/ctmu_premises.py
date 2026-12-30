"""Which assumptions let us infer that reality has an internal explanation?

Reconstruction of 25:39–25:53 and 1:03:35–1:03:55 in YouTube N-bRM1kYuNA.
Tested with Python 3.12, cvc5 1.5.0 and z3-solver 5.5.0.0.
    python -m pip install cvc5 z3-solver
    python ctmu_premises.py

Assume explanations, if any, are internal or external (inclusive 'or').
Causal closure rules out external influence. An external explanation could
be noncausal unless an additional premise excludes that possibility.
The goal is deliberately weak. An explanation within reality need not mean
that the whole of reality explains itself. This model says nothing about
the truth of the candidate premises.
"""
from itertools import combinations
import cvc5
from cvc5 import Kind
import z3

NAMES = ("internalExplanation", "externalExplanation", "externalInfluence",
         "someExplanation")


def propose():
    """Ask for a consistent sufficient condition from a restricted vocabulary."""
    tm = cvc5.TermManager()
    s = cvc5.Solver(tm)
    s.setLogic("QF_UF")
    # Keep the named assumptions available to the grammar during preprocessing.
    s.setOption("simplification", "none")
    s.setOption("produce-abducts", "true")
    b = tm.getBooleanSort()
    internal, external, influence, some = [tm.mkConst(b, n) for n in NAMES]
    term = tm.mkTerm
    s.assertFormula(term(Kind.NOT, influence))
    s.assertFormula(term(Kind.EQUAL, some, term(Kind.OR, internal, external)))

    # Do not let the solver simply repeat the desired conclusion.
    p = tm.mkVar(b, "Premise")
    grammar = (tm if hasattr(tm, "mkGrammar") else s).mkGrammar([], [p])
    grammar.addRules(p, [
        tm.mkBoolean(True),
        some,
        term(Kind.IMPLIES, external, influence),
        term(Kind.IMPLIES, influence, external),
        term(Kind.AND, p, p),
    ])
    answer = s.getAbduct(internal, grammar)
    if answer.isNull():
        raise RuntimeError("cvc5 returned no condition.")
    return str(answer)


def audit(proposal):
    """Check cvc5's exact answer, then test every subset independently."""
    symbols = {name: z3.Bool(name) for name in NAMES}
    internal, external, influence, some = symbols.values()
    base = [z3.Not(influence), some == z3.Or(internal, external)]
    candidates = {
        "A": some,
        "B": z3.Implies(external, influence),
        "C": z3.Implies(influence, external),
    }

    def possible(*extra):
        solver = z3.Solver()
        solver.add(*base, *extra)
        result = solver.check()
        if result == z3.unknown:
            raise RuntimeError(solver.reason_unknown())
        return result == z3.sat

    proposed = z3.parse_smt2_string(f"(assert {proposal})", decls=symbols)[0]
    if not possible(proposed) or possible(proposed, z3.Not(internal)):
        raise AssertionError("The proposed condition failed independent validation.")
    print("Z3 confirmed the cvc5 condition is consistent and sufficient.")
    print("A = Reality has some explanation.")
    print("B = An external explanation implies external influence.")
    print("C = External influence implies an external explanation.")
    print("Extra premises | Possible values for an internal explanation")
    sufficient = []
    for n in range(len(candidates) + 1):
        for subset in combinations(candidates, n):
            assumptions = [candidates[key] for key in subset]
            can_be_true = possible(*assumptions, internal)
            can_be_false = possible(*assumptions, z3.Not(internal))
            outcome = {(True, True): "true or false", (True, False): "true only",
                       (False, True): "false only", (False, False): "inconsistent"}
            print(f"{', '.join(subset) or 'none':14} | {outcome[can_be_true, can_be_false]}")
            if can_be_true and not can_be_false:
                sufficient.append(set(subset))
    minimal = [a for a in sufficient if not any(b < a for b in sufficient)]
    print("Minimal sufficient subsets among these choices:",
          [sorted(a) for a in minimal])
    if minimal != [{"A", "B"}]:
        raise AssertionError("The expected result for this example changed.")


if __name__ == "__main__":
    condition = propose()
    print("cvc5 proposed", condition)
    audit(condition)
