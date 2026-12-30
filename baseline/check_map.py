#!/usr/bin/env python3
"""Check finite reconstructions of closure for the question why reality exists."""

from itertools import product

from z3 import And, Bool, Implies, Not, Or, Solver, is_true, sat, unsat


class Ground:
    def __init__(self, name, *, inside):
        self.name = name
        self.inside = inside
        self.affects = Bool(f"{name}_affects")
        self.answers = Bool(f"{name}_answers")


def solve(premises, *claims):
    solver = Solver()
    solver.add(*premises, *claims)
    status = solver.check()
    if status == sat:
        return status, solver.model()
    if status != unsat:
        raise RuntimeError(f"Z3 could not decide the check: {solver.reason_unknown()}")
    return status, None


def describe(model, grounds):
    return ", ".join(
        f"{ground.name}(inside={ground.inside}, "
        f"affects={is_true(model.eval(ground.affects, model_completion=True))}, "
        f"answers={is_true(model.eval(ground.answers, model_completion=True))})"
        for ground in grounds
    )


def main():
    whole = Ground("whole", inside=True)
    proper_part = Ground("proper_part", inside=True)
    outsider_candidate = Ground("outsider_candidate", inside=False)
    grounds = (whole, proper_part, outsider_candidate)

    # The target 'why does reality exist?' is fixed as essential and meaningful.
    # An answer here means a ground for that target, not a sentence uttered about it.
    causal_closure = And(*(Implies(g.affects, g.inside) for g in grounds))
    reference_closure = And(*(Implies(g.answers, g.inside) for g in grounds))
    no_gaps = Or(*(g.answers for g in grounds))
    internal_answer = Or(*(And(g.answers, g.inside) for g in grounds))
    whole_answer = whole.answers

    assumptions = (causal_closure, reference_closure, no_gaps)
    conclusions = (
        ("Internal answer exists", internal_answer),
        ("Whole itself answers (stronger optional reading)", whole_answer),
    )
    # Flags indicate which rules are imposed. An omitted rule may still hold.
    for flags in product((False, True), repeat=len(assumptions)):
        causal, reference, no_gaps_required = flags
        premises = tuple(formula for formula, enabled in zip(assumptions, flags) if enabled)
        consistency, _ = solve(premises)
        if consistency != sat:
            raise AssertionError(f"Inconsistent premises at {flags}")
        print(f"Causal closure={causal}, reference closure={reference}, "
              f"no gaps={no_gaps_required}: premises {consistency}")

        for label, conclusion in conclusions:
            positive, _ = solve(premises, conclusion)
            negative, countermodel = solve(premises, Not(conclusion))
            expected_negative = (unsat if conclusion is internal_answer and
                                 reference and no_gaps_required else sat)
            if positive != sat or negative != expected_negative:
                raise AssertionError(f"Unexpected outcome for {label} with {flags}")
            print(f"  {label}: {positive}; negation: {negative}")
            if countermodel is not None:
                print(f"    Countermodel: {describe(countermodel, grounds)}")

    print("Verified all 8 premise sets and both readings in the three-ground model.")


if __name__ == "__main__":
    main()
