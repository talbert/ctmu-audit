# Phase 29 — Does compensation erase the difference a choice makes?

## Claim and decision

**[Choice and value](../GOALS.md).** [Phase 22](Foreknowledge.md) identified a possible outcome for every act. [Phase 24](Value.md) distinguished a meaningful choice from a net gain. [Phase 28](Contrast.md) asked what is settled conditional on other decisions. The [attributed CTMU Q and A, PDF p. 184][qa] explicitly allows local failure while requiring compensation. Can every act be accommodated and still make a difference to how well the whole can do?

If preserving the global aim requires all acts to be as good as one another, the account needs a separate basis for judging harmful action. If only a stronger reading than Langan requires has that consequence, identify what his distinction can sustain and exactly what would discriminate between the readings. Avoid assigning a numerical cost to a soul or assuming an external standard.

## Source fidelity

| Claim or interpretation | Basis | Status | Effect of relaxing it |
| --- | --- | --- | --- |
| A local failure can coexist with global teleology through compensation. | [Attributed Q and A, PDF p. 184][qa] | Claim to test, original exchange unverified | Some acts could defeat the aim. |
| Local gain can coincide with costs for others. | [The Art of Knowing, pp. 65–67][cost] | Example | The question of damage would not arise. |
| Local and global optimization coexist with residual mismatch. | [2002, pp. 36 and 44][local] | Grant a common global comparison | A mere tendency to improve may give less. |
| Distinguish providing an outcome, meeting an essential requirement, and preserving the best attainable results. | Audit interpretations | Added | Collapsing these would settle the dispute by definition. |

Grant the strongest form of feedback. Let the rest of the history respond differently to each possible act. Do not require one response to work for every act, advance knowledge, or a fixed causal sequence. Ask separately when comparing a change of act with everything else fixed is legitimate. Look for a primary argument that selects one standard. Stop if this only restates the Phase 17 utility test or Phase 22 provision.

## Evidence and objections

### What exactly is repaired?

Imagine that gaining wealth costs others something they could have kept. Someone else intervenes. The system continues, the balance sheet recovers, and the people who paid the cost may still have lost out. Which of these outcomes would count as success in the CTMU?

[Printed pp. 65–69 of *The Art of Knowing*][cost] put the difficulty in one argument. Reality selects for value on its own terms. The wealth example on **printed p. 66** distinguishes the value of a goal from the cost of the means to an aggregate that includes other people and the Earth. Pages 67–69 connect enforcement of the overall purpose with the possibility of improving the balance through choosing and vetoing well. This gives a stronger basis for the question than the interview alone.

Three further distinctions matter.

1. **Provision and adaptation.** [Printed p. 45][acts] allows an outcome for each act without identifying the act in advance. At [33:36–34:21][adjust], Langan describes adjusting to available resources and approaching the same end. Approaching an end need not achieve it. Neither passage gives one guaranteed response to all possible failures.
2. **Requirements and optimization.** In [“Is Reality Arbitrary?”][criteria] Langan separates general requirements for continuing existence from the freedom and variety they permit. But [Diagram 13, p. 36][local] also proposes context-specific global maximization alongside local maximization. [Page 44][deviation] allows residual mismatch. The attributed [Q and A, PDF p. 194][optimal] makes optimal self-actualization the aim. Reducing that aim to survival alone would miss the strongest reading.
3. **Loss and integrity.** The attributed [reply on PDF pp. 178–179][loss] allows intentional net loss to the whole. The proposed responses include restoring a relationship or excluding the wrongdoer to protect integrity. [PDF p. 184][qa] explicitly requires compensation for failure by an individual or species. These passages do not say that the original victims recover their losses or that any number of simultaneous failures can be repaired. We could verify the compilation but could not authenticate the original exchanges.

The attributed [Introduction, PDF p. 151][sum] even proposes a sum over sentient agents through space and time. Compare [2002, p. 46][grammar], which counts the grammar’s own utility and its relations to agents. A sum is a real proposal. The passages leave the common units, reference history and treatment of later repairs unspecified. We should not assume a final score for humans alone.

### Three demands with different consequences

**Refinement after reading the sources.** Test a comparison across possible complete histories, even allowing the rest to respond to an act. The [Lean file](Compensation.lean) fixes a background, a set of acts and a set of response labels. For act A, some responses r are feasible. A response can include an adjustment by anyone, an altered law, or a whole subsequent history. The label can be reused only where the same adjustment makes sense. No temporal direction is assumed.

Write v(A,r) for the global value of that history. Assume a **common reflexive and transitive comparison** ≤ across histories. Neither numbers nor complete comparability are required. This is an added assumption. If even the comparison changes with the history, an independent way of comparing the standards is needed. The test applies to a particular substitution A → B, with all joint effects inside the response. Quantifying over acts need not include arbitrary simultaneous interventions.

An upward goal is a condition that remains satisfied when value weakly improves. The three demands below concern acts with at least one feasible response each.

| Demand | Precise meaning | What follows |
| --- | --- | --- |
| Preserve a requirement | For one specified goal, B has a successful response, or more strongly every feasible B response succeeds. | Even the stronger guarantee permits losing other goals. |
| Preserve attainable value | For **each** feasible A response r, **some** feasible B response s satisfies v(A,r) ≤ v(B,s). Say B covers A. | This is equivalent to keeping every upward goal attainable under A within reach under B. |
| Guarantee the same range of successes regardless of response | Every upward goal attainable under A is achieved by **every** feasible response to B. | This is equivalent to every feasible B value being at least as good as every feasible A value. |

**Proof.** An equal or better response preserves any upward goal. Conversely, for any feasible A response take the particular goal of doing at least as well as that response. It is attainable by reflexivity. Apply the proposed preservation rule to it. The same argument works for guaranteed success (`covers_iff`, `robust_iff`). The second demand allows a different response for each comparison. A mechanism might guarantee one goal by selecting only some feasible responses. Requiring every response to succeed is deliberately stronger. Empty response sets make some universal statements vacuous. The formal results keep feasibility explicit.

**The strongest positive conclusion.** Suppose one act allows a genuinely greatest result among **all** feasible histories. Another act covers it exactly when that act can also reach a global best. Consequently, given an attained global best, mutual coverage among all acts is equivalent to every act being compatible with global optimality (`restore_best`, `mutual_iff`). Matching that best suffices for every comparison by transitivity. There need not be a single best response label shared by the acts.

This yields a precise conflict. Suppose every act remains available, every such act can be completed to a global optimum, **and** a bad act necessarily leaves the whole worse off than some attainable alternative, even after all possible repairs. Those claims cannot all hold. We found no passage independently committing Langan to this combination. Optimizing within new constraints can leave the earlier opportunity lost.

### When a harmful act really does eliminate a possibility

One guaranteed outcome per act suffices for a simple counterexample. Let A yield 2 and B yield 1. Even if every feasible response guarantees at least 1, only A reaches 2 (`floor_without_recovery`). The claim that a particular requirement is protected therefore has less force than preserving all attainable value.

A subtler question is whether B does harm when we hold the response fixed. A B response r is **maximal** if no B response strictly improves on it. There may be incomparable alternatives. Suppose even one such r is transferable to A, and A is strictly better at r. Then B loses the goal of doing at least as well as A at r (`lost_goal`, `no_cover`). A B response meeting that goal would strictly improve on r, contradicting maximality. This works without a greatest history.

The reviewer pressed both qualifications.

- **Transferability.** Suppose the one shared response yields 2 for A and 0 for B. A alone allows a second response yielding 0. B alone allows a third yielding 2. Both recover the same maximum despite strict harm in the shared case. The best B response cannot be reused under A. Changed resources make this a real issue for interpreting the interview.
- **Attainment.** Suppose all responses are available under both acts. For each natural number n give A level n + 1 and B level n. Put a ceiling above every finite level that neither reaches. B loses at every fixed response, but can match A at n by using n + 1. Thus even bounded values allow mutual coverage (`ceiling`, `strict_everywhere`, `repairable`, `no_peak`). Equivalently, the levels can be read as n/(n + 1) below 1. The example assumes no fixed positive minimum size of a loss. Nor does the lack of maximal B responses suffice for recovery. If A can reach the ceiling, B still fails to match it.

**A limit on the ceiling example.** On a bounded real scale, assume B has a feasible response, full reuse holds and the loss is always at least some fixed positive amount. Choose a B value closer to its least upper bound than that amount. Transferring the response to A then gives a value above the bound, so B cannot match it. This supplementary argument uses the least upper bound property of the reals. The Lean result requires no such scale. We found no independent basis for a minimum loss.

### Who benefits?

[Phase 24](Value.md) allowed something to matter to a particular beneficiary. A higher global value protects a particular interest if **every relevant equal or better replacement preserves that interest**. Under this further assumption, coverage suffices to retain the possibility of satisfying that interest (`protected_interest`). This is sufficient. A favorable replacement could exist even when some others fail the test.

Even exact maximization of a sum does not provide that protection. Give two people (1, 0) under A and (0, 1) under B. These are the only histories. Both are best under their sum. Under B the first person can never regain what A would provide (`redistribution`). The example can hold all other contributions constant. It tests aggregation without pretending that this particular allocation describes actual people or that every value reduces to a sum.

[Phase 17](Utility.md) tested which alternatives a comparison excludes. [Phase 22](Foreknowledge.md) tested the availability of outcomes and the compatibility of policies with observations. [Phase 28](Contrast.md) tested reasons with part of a history fixed. Here a response can itself change. Coverage tells us which opportunities remain possible after substitution. It supplies neither the policy by which they are secured nor a conscious subject who chooses it. The [earlier ethics result](Ethics.md) still allows harmful components of a good history.

### Independent checks

The [Python test](compensation_check.py) uses three labeled responses per act. Each is either unavailable or assigned a value. Each act must have a response. The program enumerates upward goals independently of the pairwise test. The diamond orders two intermediate values above a common bottom and below a common top, leaving them incomparable.

| Ordered pairs of menus | Three-level chain | Four-value diamond |
| --- | ---: | ---: |
| All pairs | 3,969 | 15,376 |
| B covers A | 2,874 | 9,735 |
| Mutual coverage | 1,779 | 4,816 |
| Both reach a greatest result | 1,779 | 4,492 |
| Mutual coverage without a greatest result | 0 | 324 |
| A strictly better on nonempty overlap | 657 | 2,015 |
| Of those, every B response reusable | 279 | 875 |
| Of the same strict overlaps, mutual coverage | 138 | 288 |

The last two rows are disjoint. No strict overlap with full reuse permits B to cover A here. Every nonempty finite menu has a maximal value. The 324 cases illustrate why the theorem about a greatest result includes its existence.

The independent reviewer counted by accumulating the sets of lower values reached across response labels. All counts agreed. We clarified the checker’s last label and narrowed the obstruction to one transferable maximal response. These are counts of labeled menus. They give no estimates of real frequencies.

## Findings

| Judgment | Assessment |
| --- | --- |
| Source fidelity | Langan defends differentiation of local goals and global purpose. The compilation explicitly calls for compensation. Covering every attainable value, a fixed comparison and a greatest achievable history are added tests. |
| Mathematical validity | Coverage exactly preserves attainable upward goals. Given an attained global best, mutual coverage is equivalent to universal access to a best history. Strict loss at one transferable maximal response rules out coverage. |
| Philosophical justification | Enforcing a global requirement permits consequential harm. Summing values across agents cannot by itself justify restitution to a particular person. The standard of comparison after a failure remains unresolved. |
| Empirical adequacy | The passages do not specify independently measured values, comparable interventions or a way to identify all feasible repairs. No physical or psychological prediction follows. |

**Change to the audit.** The provision result now has a sharp limit. Even a guaranteed minimum after each act can coexist with permanent loss. At the other extreme, optimal recovery after every act would rule out an inevitable loss in best attainable global value. Both local harm and differences between actual responses could persist. The result blocks an inference from an overall purpose to personal protection and removes a blanket charge of inconsistency.

**Next decision.** Find an independently justified comparison for a concrete alleged net loss. Does Langan compare it with what the whole could have achieved had the act been avoided, including the cost and effects of all subsequent adjustments? Stop this line until a source or argument fixes that comparison.

## Reproduce

See the [setup](../README.md#reproduce-the-evidence), [report](../CTMU-Compensation.pdf) and [log](../verification.txt). This study adds 13 Lean theorem declarations. Run from the repository root.

```sh
lean studies/Compensation.lean
python3 -B studies/compensation_check.py
python3 verify.py
```

[qa]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=184
[loss]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=178
[optimal]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=194
[sum]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=151
[acts]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=55
[cost]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=75
[adjust]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=2016s
[criteria]: https://megafoundation.substack.com/p/faqs-about-reality-chris-langans-ba6
[local]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=36
[deviation]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=44
[grammar]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=46
