# Phase 17 — Can utility explain why anything happens at all?

## Claim and decision

**[Self-explanation and choice](../GOALS.md).** Langan connects the occurrence of self-configuration to its intrinsic utility in [*Cheating the Millennium*, “The Utility (Selection) Problem,” especially notes 31–32][essay]. Does this give a reason for any actualization to occur? Separately, does the account of utility rule out a possible form of reality independently of knowing which form obtains?

[Phase 16](Selection.md) found no inference from closure alone to an act of selection. [Phase 11, §4](Telic.md) tested cross-context comparisons and alternative measures of fit. Here we ask what a utility principle itself commits us to before assigning a score.

- If the proposed standard rules out nonactualization on independent grounds and forces an actual outcome, it could supply a missing step in the case for occurrence. A restriction only on which forms qualify would still narrow the scope for selection.
- If every apparent success can be accommodated by choosing the criterion to match it, the burden shifts to independent conditions on how criterion and outcome fit together. We must test the strongest conditions we can identify before drawing that conclusion.

## Source fidelity

| Claim | Locator | Status | What changes if weakened |
| --- | --- | --- | --- |
| Self-actualization is its own goal. Intrinsic utility helps explain its occurrence. | [“The Utility (Selection) Problem,” note 31][essay] | Claim under test | A goal could describe the process without implying its occurrence. |
| Reality defines its own standard of rationality. Purpose can have a functional reading. | [Same section and note 32][essay] | Stated | The argument need not invoke human preferences. |
| Syntax and states constrain one another. Generalized utility concerns their fit. | [2002, pp. 35–38][primary] and [pp. 44–46][fit] | Stated in varying strengths | A tendency to improve need not attain a maximum. |
| Separate occurrence, selection among forms and later adaptation. | Audit distinctions | Added | Treating these as a single act requires an argument about the scope of the criterion. |
| Compare standards fixed independently, standards constrained jointly with a form and unrestricted retrospective assignments. | Audit tests | Added | Joint dependence can have real content even without an external standard. |

The strongest reading allows the process to generate its criterion and its form together, without earlier stages in physical time. We will check whether the text even treats nonactualization as an available alternative before adding such an option to any comparison.

## Evidence and objections

**Verdict.** A goal can help explain which form reality takes. To explain why anything takes form, the passages we checked rely on a further commitment to self-actualization. The key question is what requires that commitment. The argument does not turn on whether the universe has human desires.

### 1. Where does the argument start?

In [*Cheating the Millennium*][essay], start with the paragraph beginning “And now we come” in the utility section. Langan treats self-actualization as inevitable. In the paragraph beginning “Given that” he moves from self-containment through causal closure and self-determination to self-actualization. Only then does he ask how to select a form. Note 31 gives utility an additional job. The same reality acts, is the act and is its product. Langan takes this coincidence to make the process valuable in itself and offers that value as a reason for its occurrence. Note 32 permits a functional understanding of rationality.

The strongest defense treats this as an explanation by purpose. There need be no contest between something and nothing. On [p. 38 of the 2002 paper][imperative] the Telic Principle requires a self-selecting structure. [Page 44][fit] identifies the principle with a distributed choice to exist. In [“Is Reality Arbitrary?”][later], the bracketed argument assigns origin, potential and actualization to reality by closure. On this reading, utility describes what a necessary process is for. Its explanatory force depends on the case for necessity.

This reading avoids the need to price nonexistence. It also leaves two different claims to assess. If reality exists, it must have a certain structure. Must something with that structure exist? Calling the purpose internal answers a question about its source. [Phase 16](Selection.md) explains the remaining difficulty with deriving activity from closure. A unity of agent, act and product may account for the value of an act already granted. We found no independent argument in these passages that value requires the act to occur. This diagnosis concerns the proposed inference. It does not assume that all explanations by purpose fail.

### 2. Does the standard rule out any forms?

There is real content to test. The [essay][essay] distinguishes potentials compatible with physical laws from those the laws exclude. Notes 34–35 concern particular possibilities and constraints. If a potential violates a fixed law, removing it narrows the feasible set. This alone leaves open how two forms satisfying the law compare, especially when the laws themselves may vary.

[Diagram 2, pp. 6–7][feedback] lets laws, states and their evaluation develop together. A retroactively defined standard can impose constraints. [Page 35][primary] describes a tendency to maximize utility. [Diagram 13, p. 36][diagram] gives the global and local processes stronger maximizing roles. [Note 46 of the essay][essay] also speaks of maximization over regions. These claims differ in scope. A sequence can begin below the best rank, improve, and stay at the top thereafter. Even that strong long-run behavior permits a poor first result. We test **exact maximization** as a favorable case for excluding outcomes, with ties allowed. No probability law is assumed.

[Page 44][fit] offers the clearest comparison. Consider two feasible combinations of laws and states. Suppose we can establish that B has less total mismatch between them than A, without drawing on which one prevailed. Grant the further reading that less mismatch strictly improves utility. Then A cannot maximize. If less mismatch only guarantees that B is at least as good, A could tie. If A and B use different standards of fit, we need a reason to compare them. The passage supplies an aim. It does not settle these comparisons for a specified pair of complete alternatives.

#### Which comparisons suffice?

[Utility.lean](Utility.lean) uses natural numbers only to record order and ties. Each arrow from A to B requires B to be at least as good as A, or strictly better for a strict arrow. Follow arrows in their stated direction. Every form reaches itself in zero steps. Take any set of feasible forms whose requirements admit at least one ranking with a finite upper bound. Allow **every** natural-number ranking satisfying these requirements. No bound on the number of forms is needed.

| Question about a particular form X | Necessary and sufficient condition | Lean result |
| --- | --- | --- |
| Can X tie for best or win outright under some ranking? | No path starting at X contains a strict step. | `possible_iff` |
| Can X win outright under some ranking? | X reaches no distinct form. | `sole_iff` |
| Is X among the best under every ranking? | Every form reaches X. | `forced_iff` |

For example, suppose B is at least as good as A and C is strictly better than B. C outranks A even without a direct comparison. Replace the strict step with a weak one and all three can tie. C is still guaranteed a place at the top if these are the only forms. This is weaker than requiring C to win alone.

**Why the converses hold.** Start with one bounded ranking. If no strict step is reachable from X, move everything reachable from X to a shared new highest rank. Every arrow from that group stays inside it. All remaining comparisons still hold. If only X is reachable, it wins alone. Conversely, if Y cannot reach X, raise everything reachable from Y above the old ceiling while preserving its internal ordering. Now Y beats X. The proof constructs possible rankings to test what follows from the requirements. It does not propose these rankings as physical laws.

**Limits.** A cycle containing even one strict step makes the requirements inconsistent. Rejecting all outcomes on that basis would explain nothing. A consistent finite system automatically has a bounded witness. For infinite systems, consider an isolated X alongside an endless strictly increasing chain. The chain admits natural ranks but eventually exceeds any rank assigned to X. X has no outgoing arrow and still cannot win. Also, if a separate requirement bans ties, even a single weak arrow from A to a distinct B excludes A. The table assumes the listed comparisons exhaust the restrictions.

### 3. What if a form helps define its own value?

Fix a rule assigning comparison requirements to each proposed form. Keep the feasible alternatives common in this test. A proposal X is compatible if **some** ranking satisfies the requirements conditional on X and places X at the top. [`joint_iff`](Utility.lean) applies the first test above to that proposal’s requirements. Different proposals can have different witnesses. No step needs to occur earlier in time. Additional conditions connecting those rankings across proposals could eliminate witnesses.

Consider one rule that assigns each proposal X a unique favorite f(X), strictly above every rival. Every proposal’s comparisons are consistent. Yet a joint solution exists exactly at a fixed point, f(X) = X, by `prefer_coherent` and `prefer_iff`. These are audit examples introduced to distinguish readings.

| Rule on two forms | Favorite given A | Favorite given B | Compatible proposals |
| --- | --- | --- | --- |
| Favor the proposal | A | B | Both |
| Always favor B | B | B | B alone |
| Favor the other form | B | A | Neither |

The last row has a unique best alternative in each case and no jointly acceptable solution. The first row always succeeds, just as choosing a ranking to endorse whatever happened would succeed. A standard can be internal and still constrain the outcome. The decisive issue is which relations between proposals and standards the theory rules out. No conclusion here requires the universe to choose its laws sequentially, or attributes one of these three rules to Langan.

### 4. Would any actualization outrank none?

This is an **additional comparative reading**. In [2002, p. 27][potential], Langan describes “nothingness” as unbound potential with zero constraint. That description gives no utility score. Unrestricted potential, an empty physical universe and absolute nonexistence need not be equivalent. In an [attributed reply to Rex Kerr, PDF p. 390][contrast], nonexistence serves as a convenient contrast when assessing the information in an observation. Information gained by ruling something out does not establish how desirable it is. The original exchange has not been verified.

[Nonactualization.lean](Nonactualization.lean) tests the comparison even if we grant it. Start with a total preorder on the forms, allowing ties. Add one option, `none`, and preserve every comparison between forms. A successful ranking must have at least one best option, and every best option must be a form. By `comparison_iff`, **both** of the following are necessary and together they suffice.

1. A best form exists.
2. At least one form strictly outranks `none`.

The form in the second condition can be any form. A best form ranks at least as high, so it too beats `none`. Conversely, if the best form failed to beat `none`, the latter would also be best. Once attainment is granted, the extra strict comparison carries precisely the remaining claim about the optimal set. That identifies what needs a reason. It does not prove that the reason must be circular.

Hold fixed a ranking with a best form. Place `none` above every form, tie it with the best, or put it below every form. All three extensions preserve the entire original ranking. In a tie a separate rule could favor a form. Remove attainment and even strict superiority to `none` everywhere can fail to yield a winner. In `unattained`, every natural number beats `none` and every number loses to its successor.

**Could summing benefits settle it?** A [compiled text, PDF p. 151][sum] discusses a sum over sentient agents for ethical purposes. [Pages 185–186][agents] discuss possible futures and individual contributions. Even if we extend that sum to cosmic alternatives, assign an empty sum to nonactualization and assume a common scale, we still need some feasible form with positive net benefit and an attained best form. A world containing beneficiaries could also contain costs. Applying a rule for comparing futures to the absence of any future needs justification.

**A best option can go unchosen.** The predicate marking selected options can be empty and still satisfy the condition that every selection is optimal (`silent`). Selecting `none` and making no selection are distinct. With an attained best option, every nonempty optimal selection contains a form exactly when the ranking succeeds as defined above (`guarantee_iff`). If `none` is best, selecting only `none` defeats the guarantee. Identifying selection with realization is another substantive step unless built into the definition of selection. In that case requiring a selection already requires an act.

### 5. Independent review and checks

[The Python check](utility_check.py) first lists all complete rankings with ties, then computes winners directly and compares them to graph reachability. Each ordered pair of distinct forms carries no requirement, a weak requirement or a strict one. It tests the three criteria above plus the strict cycle test for inconsistency. In a separate pass it inserts a null option in every position, including ties.

| Forms | Rankings | Systems | Consistent | Inconsistent | Extensions by one option |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 0 | 3 |
| 2 | 3 | 9 | 6 | 3 | 13 |
| 3 | 13 | 729 | 178 | 551 | 75 |

All 739 systems and 91 extensions passed. For three forms there are 534 pairs of a consistent system and a form. Of these, 366 can be best, 162 can win alone, and 210 are always among the best. Categories overlap. This finite check covers fixed comparisons and null extensions. Lean separately checks dependence on the proposal, the infinite example in `unattained` and the distinction between ranking and acting.

The independent reviewer checked both Lean files and reproduced the counts by generating the labelings compatible with each ordered partition. The strongest objection was that requiring a null score would prejudge the explanation by purpose. We restricted that test to the comparative reading. Review also prompted the explicit no-selection test, the unbounded chain and tie restrictions above, and a check of the regional maximization citation against the republication. The numbered note there is 46. The source distinctions and model refinements in this section follow the initial questions above.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | The essay treats self-actualization as inevitable and also appeals to its intrinsic utility in note 31. The 2002 paper gives a functional aim. The audit adds the precise comparison rules, exact global maximization across complete forms and the optional null competitor. |
| Mathematical validity | The comparison criteria and the necessity and sufficiency of attainment plus strict superiority hold on their stated domains. Coherent individual rankings can lack a joint solution. Optimality alone permits inactivity. |
| Philosophical justification | Joint dependence can impose genuine restrictions. No cited argument independently forces the occurrence of an act from its utility. On the constitutive reading the burden falls on the necessity of self-selection. |
| Empirical adequacy | These are logical tests. A physical test would need identifiable feasible alternatives, an independent way to compare their fit and a rule connecting that comparison to observations. A strictly worse observed outcome could challenge exact maximization given those conditions. A tendency would need its own quantitative prediction. |

**Change to the audit.** [Phase 11](Telic.md) supplied measures. We now know which ordinal comparisons would suffice for a real exclusion even without numerical calibration. The stronger claim that any self-defined standard is empty would be mistaken. The [phase 16](Selection.md) verdict on self-explanation stands. Utility has yet to supply the missing reason that selection must occur.

**Next decision.** [At 1:02:32–1:03:55][life], Langan links the inevitability of life to the value the universe has for secondary agents. Does his case require every valuable reality to contain such beneficiaries? Check the [attributed argument in *CTMU and God*, PDF pp. 185–186][agents] on sensors and intelligence. Compare the essay’s account of intrinsic value in a coherent law–state relationship with [the interview’s account of levels of consciousness][levels]. Distinguish life, a sophisticated self-model and minimal recognition before formalizing anything further. Stop extending the rankings unless a source specifies new comparisons.

## Reproduce

With the [tested setup](../README.md#reproduce-the-evidence), run from the repository root. The phase adds 22 Lean theorem declarations and one standard-library Python program. See the [verification record](../verification.txt) and the [four-page report](../CTMU-Utility.pdf).

```sh
lean studies/Utility.lean
lean studies/Nonactualization.lean
python3 studies/utility_check.py
python3 verify.py
```

[feedback]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=6
[potential]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=27
[primary]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=35
[diagram]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=36
[imperative]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=38
[fit]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=44
[sum]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=151
[agents]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=185
[contrast]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=390
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[later]: https://megafoundation.substack.com/p/faqs-about-reality-chris-langans-ba6
[life]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3752s
[levels]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11894s
