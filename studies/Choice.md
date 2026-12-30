# Does global telic selection give an individual a choice?

Langan describes laws and states as mutually refined, with global and local utility guiding selection. His interview describes telons adapting their means to preserve a goal, argues that individuals inherit free will as components of the universe, and acknowledges constraints from external conditions. The model tests whether global and local maximization, with room for adaptation and competing laws, imply that an agent can do otherwise or change whether its goal is achieved. [Langan, *The Cognitive-Theoretic Model of the Universe* (2002), pp. 35–38](https://www.infolab.ho.ua/Langan_CTMU_092902%281%29.pdf#page=35) · [Jaimungal interview, 33:24–34:21](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=2004s) · [51:35–51:54](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3095s) · [53:15–53:27](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3195s)

## Model

The solver compares 32 candidate pairs of a law and a two-decision history. A history specifies the resource and the agent’s command at each decision. Law 0 requires the first resource to be 0. Law 1 requires the second resource to be 1. Each law also determines which commands are permitted and which reach the goal. The two laws share the resource sequence `(0, 1)`, so the model can compare laws with the resource change held fixed.

Local utility awards five points for reaching the same goal at either decision and one for using the command that matches the resource. Global utility sums the local scores and adds two points for a resource change. The test grants exact global maximization over all feasible law–history pairs and local maximization over permitted commands at each selected decision. The selected agent uses command 0 then command 1 and reaches its goal twice. A feasible history under law 1 uses the opposite second command and scores 8. The selected history scores 14. The selected agent also has a feasible lower-scoring alternative at the first decision.

An individual alternative keeps the law, both resources, and the first command fixed while changing the second command. Outcome control requires that this change also flip goal achievement. The solver varies the availability and effect of the alternate second command in the selected setting. The first four checks use the same utilities and selected record above.

## Results

| Added condition at the second decision | Z3 | What the check shows |
| --- | --- | --- |
| The alternate command is infeasible | SAT | A globally available law–history alternative can coexist with a forced local command. |
| With the same two global maxima the alternate command is feasible and misses the goal | SAT | Exactly the same two global optima can also coexist with local control. |
| The alternate command is feasible and preserves the goal | SAT | Two local commands can differ in utility while achieving the same goal. The alternate scores 13 globally. |
| The alternate command is feasible and misses the goal | SAT | The same selection premises permit local control over goal achievement. The alternate scores 8 globally. |
| The alternate command is feasible and belongs to a globally maximal history | UNSAT | In this scoring setup, the selected command beats the alternative even when both achieve the goal. |
| Under the terminal-goal score, exactly two law–history pairs globally maximize utility and the alternate command is infeasible | SAT | A choice between globally optimal configurations can coexist with a forced local command. |
| With the same two global maxima the alternate command is feasible and misses the goal | SAT | Exactly the same two global optima can also coexist with local control. |

The terminal-goal score awards five points for achieving the final goal, one for matching the initial command to the initial resource, and two for a resource change. It keeps the original local utilities. The histories under laws 0 and 1 both score 8, and every other feasible law–history pair scores lower. In the fifth check the selected law permits only command 1 at the second decision. In the sixth it also allows command 0, which fails there.

The first witness tests alternatives at a particular constrained decision. The agent still has a choice earlier. The second witness grants alternatives at the focal decision and leaves goal achievement invariant. If the paper’s description of local telors as acting freely and independently is read as already asserting local control, that reading supplies an additional premise. The test isolates what follows from optimization and the existence of multiple global configurations.

The compatibility conditions and score functions are finite modeling choices. Global freedom here means a menu of distinct feasible law–history pairs. Local control here means goal sensitivity to a command treated as an input where permitted. The model leaves the origin of laws, long-run dynamics, physical indeterminism and metaphysical free will open. The earlier finite-path result in [CTMU.lean](../baseline/earlier/CTMU.lean) checked backward goal reachability under a fixed transition relation. This search varies the law and compares global feasibility, local feasibility and the effect of a local intervention.

Run `python3 choice.py` with `z3-solver` installed. Verified with package version `5.5.0.0` and solver version `5.5.0`.
