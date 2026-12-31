# Phase 24 — Does meaningful choice require a self-causing world?

## Claim and decision

**[Self-explanation](../GOALS.md).** Grant that a person freely chooses a worthwhile end. [The Art of Knowing, printed pp. 59–64][book] connects the value of such choices to the origin of reality. [Phase 23](Authorship.md) asked whether freedom passes from the whole to a person. Here we test the other direction.

- If the value of a choice independently requires an adequate internal cause of the whole, [Phase 20](Existence.md) gains a route to an answer that closure alone lacked.
- If even objective value can guide action while the existence of the system remains unexplained, [Phase 17](Utility.md) gains a limit on what **actual** meaningful action establishes, even when inactivity is excluded.

## Source fidelity

| Premise or distinction | Basis | Status | Effect of weakening it |
| --- | --- | --- | --- |
| A meaningful choice occurs | [Book, pp. 59–63][book] | Granted for the argument | A mere possibility supplies no actual valuation. |
| No real standard operates from outside reality | [Interview, 1:03:07–1:03:55][interview] and [book, pp. 61–63][book] | Strong reading of closure | An external standard becomes an option. |
| Evaluating a goal, evaluating the whole and explaining the existence of the whole are separate tests | Audit choice | Added | Identifying the three at the outset would decide the inference. |

The strongest rival treats valuation as part of the very process constituting reality. Check whether Langan gives reasons for this identity independent of the demand for complete explanation.

## Evidence and objections

### Two exclusions with different targets

On [pp. 60–62][book], meaning involves making a critical difference to something valuable. A person’s choice may matter practically, emotionally, intellectually or spiritually. Langan reasons that if the containing system were meaningless there would be no basis for any such value. He then requires an objective standard for the value of reality itself.

The most favorable reading gives the whole credit for enabling the good. If a particular life is valuable and the whole supplies conditions indispensable to that life, **the whole plays a critical role in something valuable**. This satisfies the role criterion if enabling conditions count. It does not require assigning a price to nothingness. If making a difference requires a comparison with a feasible alternative lacking the whole, that comparison still needs justification.

Three claims now come apart.

1. **There is value in reality.** Granted immediately. Its negation contradicts the starting case.
2. **Reality matters to that value.** The enabling argument supplies this much under the stated reading. Neither step needs a net balance for complete alternatives.
3. **Reality actively appraises itself.** Grant even an objective comparison of whole alternatives. Since the standard is real, it belongs to reality. If an actual evaluator applies it, that evaluator too is internal. This gives a clear distributed sense of self-evaluation. The presence of a standard alone leaves its use open. Even actual use by parts leaves the question of [one experiencing subject](Perspective.md) open.

On [pp. 62–63][cause], Langan starts a second exclusion. An external causal principle would need an external frame of reference. He also excludes it directly because anything causally effective is real. A value scale ranks alternatives. A causal frame specifies what determines what. The direct argument needs no identity between those functions. Indeed, p. 63 uses global self-determination to explain the ability to calibrate the standard. Reading calibration as independent evidence of that same self-determination would require a reason to reverse the inference.

At [1:03:07–1:03:55][interview], Langan appeals to beneficiaries and then to closure in arguing for self-justification. This supports the distinction between value **for** someone and a reason for the existence of the whole. We test both steps below.

### How far does a valuable end take us?

[Pages 65–66][wealth] supply a check on our interpretation. A person seeks wealth. Langan allows the pursuit to have costs for others and distinguishes the goal’s necessary global effect from the effects of particular means. The reviewer stressed that a meaningful choice can be destructive on this account. **Net gain is a separate claim.** We test it because it is one concrete way to make the proposed calibration matter.

[Diagram 13 and pp. 37–38][local] distinguish local optimization from the global process. [Page 46][grammar] includes the grammar’s own utility alongside its relations to agents. Include any independent concern for the whole among the criteria. Langan does not give a formula in these passages for settling the wealth comparison.

**Audit test added after reading p. 66.** Fix complete alternatives X, one reference alternative a, and criteria i with ordinal levels uᵢ(x) in the natural numbers. These levels need no common unit. Use the same criteria across alternatives. Include all relevant differences. Grant one global total preorder (a transitive comparison of every pair, allowing ties). Require it to respect no loss on any criterion as at least as good, and to rank an improvement somewhere without losses strictly higher. This implies identical profiles tie. Ask what follows for **every** scale meeting just those requirements. Each scale can be internal, fixed and objective in its respective account. Uncertainty about which is justified does not make any one account subjective.

**Result.** Every allowed scale ranks b strictly above a exactly when b improves at least one criterion and worsens none. A goal necessarily improves on a across all these scales and all its feasible implementations exactly when **each** implementation meets that test. Require an attainable goal for a substantive result. The universal statement is vacuous for an empty set of means.

[Lean](Value.lean) proves this without a bound on the number of alternatives or criteria. Given a base scale, put any single criterion first and use the base scale for ties. This preserves every required improvement. Any loss can therefore defeat unanimous gain. If one criterion improves and another worsens, prioritizing each in turn gives opposite strict judgments over the very same alternatives. If nothing changes, the weak condition forces a tie. The converse follows directly from strict responsiveness. The last theorem exchanges the two universal quantifiers. It does not claim that one ranking makes every implementation worse when the test fails.

- Drop strict responsiveness and a constant ranking defeats strict gain. Drop weak responsiveness and distinct alternatives with identical profiles may be separated. Drop the base-scale witness and a universal claim would need a separate consistency check.
- Impose a privileged tradeoff rule and the rival priority rankings may cease to qualify. A gain with losses can then win. The question for that reading is what independently fixes the rule. [Phase 17](Utility.md) starts from comparisons already given. Here we ask which comparisons the criteria supply.

The [finite check](value_check.py) successively removes nonempty groups of minimal alternatives as tied ranks. On two criteria with three levels each it finds 197 rankings. Of 81 ordered pairs, 27 always improve, 27 always worsen and nine always tie. All 18 conflicts allow both signs and a tie. The reviewer independently enumerated grids with strictly increasing rows and columns. With 5 through 9 available labels there are 1, 20, 175, 980 and 4,116 grids. Subtract the counts using fewer labels, multiplied by the number of ways to choose those labels. This gives 1, 14, 56, 84 and 42 rankings using every label. No claim about frequencies or the true cosmic standard follows.

### Grant the whole scale. Does order require a cause of existence?

Grant even a uniquely correct scale, an actual evaluation, a genuine net improvement and a process generating its own rules and states. [Page 63][cause] accepts that the universe is uncaused from outside. It rejects internal randomness by appealing to observable coherence. This is more than the bare appeal to closure in the interview.

The [2002 paper, pp. 5–6][third] distinguishes the origin of a thing from the control of its behavior, then distinguishes ordinary feedback from feedback constituting its participants. [Page 31][random] considers both lack of causation and failure to compress information under available rules. [Page 51][regress] separately argues against causal ignorance leading to an open regress. Thus the strongest case concerns causal intelligibility. There is no need to interpret randomness as a particular probability distribution.

**Positive argument.** Fix the target. If every instance of order of this kind requires a cause of that target, the observed order gives a cause. Closure makes it internal. If the target is the pattern of activity and the process determines that pattern, this yields structural self-determination in a broad sense. If the target is why the entire process exists, the premise must apply to that existence. Calling an internal cause identical to the whole further requires the identity argument in [Phase 16](Selection.md).

**The decisive counterreading.** Keep the same internally generated states, rules, evaluations and observations. Grant that every individual change is caused and the organization calibrates itself. Take the obtaining of that entire relation as a basic fact. Nothing outside it acts, no event emerges from an earlier nothing, and no pattern of choices becomes disordered. What fails is the demand that the entire relation have a cause of its obtaining. This is a counterexample to the weaker inference, not a model of the full CTMU.

The exact cost can be seen without another simulation. Write O for observed order and C for a cause of the whole process existing. At this particular case, given O, **(¬C → ¬O) is classically equivalent to C**. The forward direction rules out ¬C by contradiction. The reverse follows because C excludes the antecedent. Without O the conditional could hold even if C were false. A general principle across worlds would be stronger and could be defended independently. Observing this ordered case supplies O. It does not by itself establish that principle. Rejecting all internal disorder, or establishing a cause for every change, still leaves the scope of C unsettled.

### Does Langan supply the missing principle elsewhere?

The strongest answer identifies the process with its own production. [The 2002 paper, pp. 37–38][local] derives its telic requirement from the Metaphysical Autology Principle (MAP) and proposes cross-temporal feedback to make generation possible. [The utility essay][essay], notes 27–29, assigns metacausality its own origin and expressly stipulates generation of grammar along with state. In the utility section the argument begins with self-actualization and asks how it works. Note 31 appeals to the coincidence of agent, act and product to explain the act by its own utility. Note 32 allows a functional analogy with consciousness. On that account the evaluator is already productive.

This offers a coherent direction of explanation **conditional on generation**. It does not independently move from worthwhile choices to generation. [Note 35 of the 2002 paper][notes] asks for the origin of the rule and domain too. [MAP, pp. 20–21][map] requires answers to existential questions on the basis of their logical meaningfulness. That concerns whether a question makes sense. The critical role of a choice in a valued end is a different use of meaning. [Phase 20](Existence.md) assessed the stronger explanatory requirement directly. Accept it and the basic-fact rival is excluded. We have found no additional reason in the value argument to accept it.

## Findings

| Judgment | Assessment |
| --- | --- |
| Source fidelity | Langan distinguishes local aims from net effects and external acausality from internal disorder. The unrestricted family of responsive rankings and the basic-fact rival are audit constructions. |
| Mathematical validity | A gain without loss suffices and is necessary for guaranteed strict improvement under the stated family. Observed order plus an appropriate causal necessity principle and closure yields an internal cause for the specified target. |
| Philosophical justification | An enabling whole can matter to a worthwhile choice. Even active global calibration leaves the need for a cause of the process itself independently undefended in these passages. A premise equivalent in this case to the target may still have a general defense. |
| Empirical adequacy | The rival preserves every observed comparison and change. A discriminating test needs a reason why the absence of an existential cause would alter a specified observable pattern. No such prediction is provided here. |

**Change to the audit.** The local argument gains a positive reading and an exact limit on claims of net improvement. The verdict on self-explanation stands even after granting actual, successful valuation. The argument from order makes a different assumption from the argument about value.

**Next decision.** Check the independent ground offered on [p. 51][regress] for excluding an open causal regress. Would an endless chain actually preclude stable rules for making distinctions? Compare [the earlier review](IndependentReview.md) and [Phase 16](Selection.md). Stop if the text only requires a complete explanation again. More ranking tables will not settle this.

## Reproduce

From the repository root with the [documented setup](../README.md), run `lean studies/Value.lean`, `python3 studies/value_check.py` and `python3 verify.py`. The [log](../verification.txt) lists four theorem checks. Two use ordinary classical Lean dependencies. The argument about order above is a prose proof.

[book]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=69
[cause]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=72
[wealth]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=75
[interview]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3787s
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[third]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=5
[map]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=20
[random]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=31
[local]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=36
[grammar]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=46
[regress]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=51
[notes]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=55
