# Phase 23 — Who exercises the veto?

## Claim and decision

**[Choice and consciousness](../GOALS.md).** At [51:35–51:47][inherit] Christopher Langan grounds human freedom in membership in a free universe. In [The Art of Knowing, printed pp. 64–68][tools] he first distinguishes using freedom from being used by it, then appeals to sensors, goals and vetoes. Does that argument close the gap?

[Phase 18](Life.md) identified when an extra distinction is indispensable. [Phase 19](Invariance.md) tested alternatives at fixed inputs. [Phase 22](Foreknowledge.md) allowed a record to track an act. Grant real consciousness, local deliberation and a causally effective contribution.

- If the sources give a reason why the person can determine whether to act, credit that step even if the whole also acts through the person.
- If the same capacities can operate under higher direction, identify exactly what further property would distinguish exercising control from transmitting it. Do not demand independence from all of reality.

## Source fidelity

| Premise or choice | Source | Status | What weakening it costs |
| --- | --- | --- | --- |
| The whole has freedom and people participate in it. | [Interview][inherit] and [book, p. 64][tools] | Grant for this test | Otherwise the question of inheritance does not arise. |
| People select goals, process information and can veto actions. | [Book, pp. 64–68][tools] | Proposed roles | A passive record misses Langan’s case. |
| Local and global operations can jointly contribute to an event. | [2019, pp. 282–290][qmm] | Strong reading | Exclusive control would rule out joint agency in advance. |
| Distinguish having an effect, controlling whether to act and originating the intention. | Audit interpretation | Added | Calling any causal contribution freedom would settle the question by definition. |

The strongest rival identifies an agent’s own goal-directed self-control with a local exercise of the whole’s freedom. Check how Langan describes the relationship before imposing a competing definition.

## Evidence and objections

### Langan sets a higher bar than participation

The most useful passage comes *before* the argument about sensors. In [The Art of Knowing, printed pp. 59–60][will], Langan describes authorship as feedback between the will and its goals. He allows physical and biological constraints. He requires both that general laws and randomness leave some structure undetermined and that people can shape that structure at will. The second requirement gives a reason to take the question of direction seriously even on his own terms.

On [pp. 61–64][value] he argues from meaningful volition to a meaningful system of value, internal evaluation and a self-determining reality. Grant the conclusion about the whole. On p. 64 he explicitly leaves open whether humans exercise that freedom or a higher level uses them. A necessary condition for meaningful volition cannot be run backwards without another premise.

Three possible bridges deserve separate treatment.

1. **The conscious veto.** On [pp. 27–32][libet], a person agrees to a project, delegates the details to unconscious processing and retains authority to approve or block a proposed step. The person may still fail to reach the final goal. This answers an objection about timing. Preparation before awareness of a particular movement need not precede conscious adoption of the project. On pp. 31–32 Langan explicitly presents this interpretation of Libet as conditional on free will. On [pp. 65–68][goals] he describes people selecting goals by their own standards and urges them to screen the means as well as the ends. The injunction relies on the capacity to veto. It supplies no further argument for how that capacity arose.
2. **One exercise at two levels.** The [2002 paper, pp. 37–38][mirror] describes cosmic freedom expressed in local systems pursuing local utility, with noise and interference limiting success. [*Is Reality Arbitrary?*, July 28, 2019][both] assigns freedom generically to God and locally to secondary agents, acting for themselves and for their highest identity. This resolves a false dilemma. Serving the whole can be an exercise of agency. The question is whether acting for oneself is established independently. The [collected introduction, PDF pp. 148–149][distributed] appeals to distribution of the whole’s self-constraint. Its account of reading and executing common laws explains coordination. To transfer authorship by the same route, the local operation must participate in setting what governs it. We treat the compilation as an attributed text.
3. **Filling a causal gap.** On [2019, pp. 283–284][levels] the local agent’s coherence and complexity enable self-modeling on behalf of the larger reality. Langan’s [mapping of Stapp’s processes, pp. 293–294][stapp] makes the division of labor unusually clear. Process 0 associates selection of the experimental question with a secondary agent already credited with generative freedom. Process 3 assigns the result jointly to primary and secondary operators. Inferring freedom to choose the question from involvement in the result would reverse the order of support. Compare the interview on [nonterminal choice][choice] and [gaps in physical causation][gaps]. A person need not consciously remember every input or control the measured result to have selected the question.

**Strong reading.** If personal agency consists in the conscious person setting a project and exercising effective oversight, grant those functions and the person has agency in that sense. Being a local expression of a larger identity is compatible with it. The more demanding issue on pp. 59–60 is whether the person can direct the part left open. The strongest texts *attribute* local self-direction. An account in which a person only implements an assigned goal disputes the derivation from weaker premises, not the consistency of the full account.

### A veto can be decisive in either account

**Audit reconstruction added after source review.** The distinction between an instruction and a person’s own goal motivates two rival explanations. Use H for a particular higher instruction or coordinating signal, never the whole of reality. Use G for the operative goal, and consider the same proposed step. The order below means which selection constrains which. It need not be chronological. These are diagnostic alternatives to joint determination, not proposed CTMU laws.

Suppose a participant in a movement task withholds a movement when a warning appears. Under one explanation a higher process assigns the goal of stopping under that warning. Under the other the participant adopts that goal and the coordinating process reflects the choice. In both cases the person evaluates the warning, consciously vetoes the movement and thereby prevents it. Grant the same causal power even when the goal is assigned. The difference concerns the origin of the standard used at the gate. This illustration adds the warning to Langan’s task.

For arbitrary types fix a nonempty relation R(h,g) describing allowed instruction and goal pairs at the chosen background. A supported instruction or goal occurs in at least one pair. Consider two procedures.

| Procedure | First selection | Remaining selection |
| --- | --- | --- |
| Instruction first | Any supported instruction h | Any goal g compatible with h |
| Goal first | Any supported goal g | Any instruction h compatible with g |

Both procedures generate exactly R. For **any** common relation D(h,g,v) from a pair to possible records v, they therefore generate the same set of records. The proof in [Authorship.lean](Authorship.lean), `same_records`, uses the same pair as the witness in either direction. A record can include the pair itself, a whole history of proposals, conscious evaluations and vetoes, or the effects of separately testing whether blocking a step prevents it. The latter comparison requires the same downstream responses under those tests. The claim concerns possibilities, not frequencies. A record independently revealing the selection mechanism would violate the common D premise.

This is a general counterexample to inferring the order from compatible records alone. In particular, take any varying prescription that assigns one goal to each instruction. In the first procedure the instruction completely fixes the goal. In the second, the goal is selected first and the coordination reflects it. Both allow the same changes in behavior across goals. If the two approval settings lead to distinct execution results, opposite verdicts really do change the result (`effective_gate`). That conditional grants effectiveness. It proves neither that both settings are available to the participant nor that selecting first implies ultimate authorship.

### What would expose the difference?

**Replace only the rule selecting the instruction.** Set it to a supported h, leaving the other selection rule intact. In the first procedure the available goals are the row R(h,–). In the second the original goal menu remains available because the later matching of h to g has been replaced. Merely *observing* h keeps the matching rule and gives the same row in both procedures.

- **Exact goal test.** The two procedures permit the same goals after every such replacement if and only if every supported instruction pairs with every supported goal (`clamp_agreement_iff`). This is a rectangle on the supported rows and columns. A missing pair gives the distinguishing replacement directly.
- **Exact veto test.** A record of a verdict can hide a goal difference. At fixed h the procedures differ on possible reports exactly when some globally possible goal gives a report that **no** goal in that row gives (`distinguishing_report_iff`). Another goal can stand in for the missing one. With one prescribed goal at h, any possible goal giving a different verdict suffices (`prescribed_goal`). This requires a stable readout even for newly allowed combinations.
- **If matching is a law.** The independent reviewer stressed that [2019, pp. 287–290][feedback] makes coordination depend on feedback and regenerates a relationship with its law. [2020, p. 482][hidden] also warns that apparent local determination may conceal distant dependencies. If R must still hold after the attempted replacement, both procedures again give the same row (`retained_constraint`). If no separate replacement makes sense, there is no such experiment. The theorem does not assume CTMU allows one.

The test thus locates a missing premise. One needs a reason to treat the matching as the effect of a replaceable selection process, or some other evidence of how the goal was formed. It would be a mistake to demand that a local expression of reality be able to violate the constitutive laws of that reality. Nor does the contrast exhaust feedback, common causes or shared authorship. Even a successful test distinguishes these two particular procedures only.

### Independent checks

The [Python program](authorship_check.py) constructs both procedures by grouping pairs in opposite directions. It regenerates their histories before and after replacement. With three possible instructions and three goals, every one of 511 nonempty relations agreed before replacement. Across 1,344 supported replacements, exactly 49 relations agreed for every replacement. Those are the 7 × 7 choices of nonempty row and column sets. Of 63 relations prescribing a single goal per supported instruction, 42 actually varied the goal across instructions. All 42 could be distinguished at the goal level.

Across 4,088 relation and binary readout pairs, 2,646 readouts varied on supported goals. Of these, 2,268 could distinguish the procedures after at least one replacement. In 252 cases across 90 relations the possible goals differed but the varying verdict still concealed the difference. The remaining 126 varying readouts were on rectangles.

The reviewer reran both files and independently checked the counts. For each of six nonconstant binary maps on three goals, one goal has a unique verdict and two share the other. There are 441 relations showing both verdicts, by excluding tables missing either side (512 − 8 − 64 + 1). To preserve both verdicts, each row must be empty or contain the singleton and a nonempty subset of the other two. This gives 4³ − 1 = 63 nonempty relations per map. Remove 7 × 3 rectangles and 42 remain. Six times 42 gives 252. These finite counts assign no probabilities.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | Langan explicitly allows personal and global agency together. His veto account assumes freedom and his quantum account assigns generative capacity to the chooser. The alternative selection orders and replacements are audit tests. |
| Mathematical validity | Both orders yield identical possible records under common downstream rules. A separately replaceable instruction distinguishes goals precisely when a supported pair is missing. Seeing the veto alone may hide the difference. |
| Philosophical justification | An effective veto can establish control over a proposed step while leaving the source of its governing goal open. The roles can coincide if the local contribution is itself self-directing. Whole membership, coordination and causal efficacy do not independently establish that stronger premise. |
| Empirical adequacy | A distinguishing study would need independent access to a coordinating instruction, a way to set it while preserving goal formation in the second account and a stable report separating the alternatives. The passages reviewed provide no such procedure. |

**Change to the audit.** [Phase 18](Life.md) left open whether information had a causal role. We now grant that role and a working conscious veto. [Phase 22](Foreknowledge.md) left authorship open because a record might follow the choice. Even testing the causal effect of the veto can miss who selected the goal. The textual case for joint agency is stronger than the isolated interview inference from membership. The derivation of personal direction remains conditional.

**Next decision.** Reverse the inquiry on [pp. 61–63][value]. Grant meaningful human choices. Does an internal standard of value for them require an objective evaluation of reality as a whole, and why would that make the whole self-caused? Compare [Phase 17](Utility.md) and [Phase 20](Existence.md). Stop extending the veto tables.

## Reproduce

Use the [repository setup](../README.md) and run from the root

```sh
lean studies/Authorship.lean
python3 studies/authorship_check.py
python3 verify.py
```

The [verification log](../verification.txt) contains six Lean results without axiom dependencies and the finite counts.

[mirror]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=37
[libet]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=37
[will]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=69
[value]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=71
[tools]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=74
[goals]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=75
[hidden]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=17
[choice]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1960s
[inherit]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3095s
[gaps]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11413s
[qmm]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=18
[levels]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=19
[feedback]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=23
[stapp]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=29
[both]: https://megafoundation.substack.com/p/faqs-about-reality-chris-langans-ba6
[distributed]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=148
