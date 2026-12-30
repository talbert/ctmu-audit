"""Finite model search for selection, local alternatives and outcome control."""

from dataclasses import dataclass, replace
from itertools import product

from z3 import And, Bool, BoolVal, If, Implies, Not, Solver, Sum, get_version_string, sat, unsat


@dataclass(frozen=True)
class History:
    law: int
    resources: tuple
    commands: tuple

    def switch_command(self, tick):
        commands = tuple(
            1 - command if index == tick else command
            for index, command in enumerate(self.commands)
        )
        return replace(self, commands=commands)


def main():
    bits = (0, 1)
    ticks = (0, 1)
    traces = tuple(product(bits, repeat=2))
    histories = tuple(History(*row) for row in product(bits, traces, traces))

    # The two unknowns describe command 0 under law 0 after the resource changes to 1.
    spare_allowed = Bool("spare_allowed")
    spare_hits_goal = Bool("spare_hits_goal")

    def allowed(law, resource, command):
        if (law, resource, command) == (0, 1, 0):
            return spare_allowed
        return BoolVal(True)

    def reaches_goal(law, resource, command):
        if (law, resource, command) == (0, 1, 0):
            return spare_hits_goal
        if law == 0:
            return BoolVal(command == resource)
        return BoolVal(resource == 1 and command == 0)

    feasible = {}
    goal = {}
    local = {}
    global_score = {}
    terminal_score = {}
    for history in histories:
        law, resources, commands = history.law, history.resources, history.commands
        compatible = resources[law] == law
        feasible[history] = And(
            compatible,
            *(allowed(law, resource, command) for resource, command in zip(resources, commands)),
        )
        for tick, (resource, command) in enumerate(zip(resources, commands)):
            goal[history, tick] = reaches_goal(law, resource, command)
            local[history, tick] = If(goal[history, tick], 5, 0) + int(command == resource)
        switch_bonus = 2 * int(resources[0] != resources[1])
        global_score[history] = Sum(*(local[history, tick] for tick in ticks)) + switch_bonus
        terminal_score[history] = (
            If(goal[history, 1], 5, 0) + int(commands[0] == resources[0]) + switch_bonus
        )

    def global_maximum(history, scores):
        bounds = (
            Implies(feasible[peer], scores[history] >= scores[peer]) for peer in histories
        )
        return And(feasible[history], *bounds)

    actual = History(law=0, resources=(0, 1), commands=(0, 1))
    first_alternative = actual.switch_command(0)
    focal_alternative = actual.switch_command(1)
    other_law = replace(focal_alternative, law=1)

    solver = Solver()
    for tick in ticks:
        alternative = actual.switch_command(tick)
        solver.add(goal[actual, tick])
        solver.add(Implies(feasible[alternative], local[actual, tick] >= local[alternative, tick]))

    # A competing law admits the opposite second command, and local optimization
    # really compares distinct scores before the resource change.
    solver.add(feasible[other_law])
    solver.add(feasible[first_alternative], local[first_alternative, 0] < local[actual, 0])

    local_alternative = feasible[focal_alternative]
    goal_control = And(local_alternative, goal[focal_alternative, 1] != goal[actual, 1])

    def check(label, query, expected, scores):
        solver.push()
        solver.add(query)
        result = solver.check()
        print(f"{label}: {result}")
        if result != expected:
            raise RuntimeError(f"Expected {expected}, got {result}: {label}")
        if result == sat:
            model = solver.model()
            for name, history in (
                ("selected", actual),
                ("other law", other_law),
                ("same-context alternate command", focal_alternative),
            ):
                description = (
                    f"  {name}: law={history.law}, r={history.resources}, a={history.commands}"
                )
                if model.eval(feasible[history], model_completion=True):
                    goals = tuple(int(bool(model.eval(goal[history, tick]))) for tick in ticks)
                    utilities = tuple(model.eval(local[history, tick]).as_long() for tick in ticks)
                    description += (
                        f", goals={goals}, local={utilities}, global={model.eval(scores[history])}"
                    )
                else:
                    description += ", infeasible"
                print(description)
        solver.pop()

    print(f"Z3 {get_version_string()}")
    solver.push()
    solver.add(global_maximum(actual, global_score), global_score[other_law] < global_score[actual])
    check("No local alternative at the second decision", Not(local_alternative), sat, global_score)
    check(
        "Two commands but no control over goal achievement",
        And(local_alternative, Not(goal_control)),
        sat,
        global_score,
    )
    check("Two commands with control over goal achievement", goal_control, sat, global_score)
    check(
        "A same-context alternative also globally maximizes utility",
        global_maximum(focal_alternative, global_score),
        unsat,
        global_score,
    )
    solver.pop()

    # Under the terminal-goal score, require exactly two maximal histories.
    solver.add(global_maximum(actual, terminal_score), global_maximum(other_law, terminal_score))
    solver.add(*(
        Implies(feasible[peer], terminal_score[peer] < terminal_score[actual])
        for peer in histories
        if peer not in (actual, other_law)
    ))
    check(
        "Two global maxima and no local alternative at the second decision",
        Not(local_alternative),
        sat,
        terminal_score,
    )


    check(
        "Two global maxima and local control at the second decision",
        goal_control,
        sat,
        terminal_score,
    )


if __name__ == "__main__":
    main()
