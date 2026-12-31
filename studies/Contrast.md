# Phase 28 — Can a free choice have a sufficient reason?

## Claim and decision

**[Self-explanation and choice](../GOALS.md).** [Phase 27](Reflection.md) found an argument from complete structure to explanation in the [attributed reply to Marc Geddes, PDF p. 195][geddes]. [Phase 20](Existence.md) granted activity and asked why it occurs. Change the test. Grant that structural determination counts as a reason. Apply the demand to a choice that [Phase 18](Life.md) allows to vary at fixed global and elementary inputs. Compare [2017, E.2][e2] and [2020, p. 485][agency].

If every difference can have an internal contrastive reason even while the outcome is free of external determination, the tension between explanatory completeness and choice diminishes. If that works only by counting the choice itself or a group of mutually dependent differences, identify the extra condition and the reading it affects. If no source connects these demands, stop. This is a test of compatibility, not another search for a missing entry in a table of reasons.

## Source fidelity

| Claim or reading | Evidence | Status | Cost of changing it |
| --- | --- | --- | --- |
| Explanation distinguishes an actuality from an alternative. | [2017, E.2][e2] and [Geddes exchange][geddes] | Interpret the strength of the contrast | A reason might merely favor one outcome. |
| A secondary agent can make a difference. | [2020, p. 485][agency] and [interview, 3:10:13][will] | Test even the strong reading from Phase 18 | Freedom might require only internal action. |
| Hold global and elementary contributions fixed. | [Phase 19](Invariance.md) | Audit assumption, subject to feedback | A difference could lie in background inputs. |
| Consider reasons for individual differences and for their joint occurrence. | [Phase 20](Existence.md) and [Geddes exchange][geddes] | Audit distinction | The account may regard a whole act as its own reason. |

Grant reciprocal determination, a global act through its participants and identity between an act and its explanation where the account allows it. Ask what changes if one requires an independently available reason for the whole contrast. Keep this separate from a demand for an earlier event in physical time.

## Evidence and objections

### Which contrast does the theory owe us?

The [2017 paper, pp. 321–322][e2] asks what distinguishes a fact from its negation. Langan gives the whole an exceptional status. For a system already satisfying his condition of inductive idempotence, identifying it can count as explaining it. [Page 327][whole] returns to this point. Grant that explanation may be structural and need not cite an earlier event. We will ask what this buys for the alternatives faced by a chooser.

Three passages bring the two demands together.

- [Diagram 2 and the accompanying discussion, 2002, pp. 6–7][cross] put law and state under joint evaluation. The standard can be internal. [Pages 36–37][local] apply this feedback to volition, mention local and global objectives, and relate teleological explanation to the Metaphysical Autology Principle. [Page 44][fit] allows local independence and continuing mismatch. Perfect complementarity is unnecessary.
- [2019, pp. 289–290][joint] allows the relationship itself and its law to be regenerated together. [Page 292][prob] argues that probabilities leave the individual transition unsettled. [2020, pp. 484–485][agency] assigns a role to local agents. The [interview at 3:10:13–3:11:05][will] locates room for freedom in incomplete physical determination. This motivates asking what settles the remaining difference. A range of possibilities alone falls short of two completions with all relevant inputs held fixed.
- The [2023 tutorial, “Teleologic Evolution”][tutorial] is particularly useful. Its MAP entry concerns **essential** structure. Its account of telic recursion describes a tendency toward higher utility. It pairs an apparently deterministic global level with creative inputs from multiple *quasi-independent* sources. We should test the demanding reading of free substitution, and allow a weaker one as well.

[Langan’s attributed answer to Russell Fred Vaughan, PDF pp. 291–292][die] illustrates the modest claim with a die. A constraint specifying the faces leaves a choice among them. The [attributed answer to Marc Geddes][geddes] asks for the explanation of why relations hold as they do. The compilation is evidence for the readings. We could not authenticate the original exchanges. We test a stronger proposal than the die example. Suppose **every** individual difference has a strict reason given the rest. Can there still be genuine alternatives for the whole?

### One criterion, different questions

**Refinement after source review.** [Phase 17](Utility.md) asked which outcomes a partial ranking could exclude. Here we grant one common ranking of complete proposals, applied even to losing alternatives. Hold the [Phase 19](Invariance.md) background fixed throughout any one comparison. A proposed law or responding global arrangement that can itself change belongs inside a proposal. The background cannot silently include the result. This grants the possibility of common comparisons without inferring them from the texts.

A proposal is **feasible** if available for comparison, **admitted** if it survives the criterion. Assume that whenever a proposal is admitted, all feasible proposals at least as good are admitted too. This covers all the best proposals, or all those reaching a threshold. The [Lean reconstruction](Contrast.lean) uses natural ranks. Ties are allowed. Ordinary improvement over time need not satisfy this assumption. We count a selection as open only when two admitted proposals differ in what we ask about. There may be no admitted proposal at all.

Fix the information held equal in a comparison and a question about its result. A **strict reason** in this test means that every admitted proposal strictly outranks every feasible proposal that agrees on that information and answers differently. This is a test of contrastive fit. It gives no direction of causal influence and need not establish the agent’s control.

**Exact test.** For any symmetric relation of agreement, a strict reason exists in this sense if and only if no two admitted proposals agree on the specified information while answering differently (`strict_iff`). Otherwise each would have to outrank the other. Conversely, if a differently answering rival of an admitted proposal did as well or better, the rival would also be admitted. The reviewer stressed that a separate tie-break could drop an equally good rival. Then uniqueness would no longer prove a strict reason under the given standard.

### What changes with the size of the question?

Consider proposals made up of coordinates. A block can be any group of them. Ask about the whole block with everything outside it fixed. A rival can change one or more coordinates inside it.

| Demand | Exact consequence |
| --- | --- |
| Every change within one specified block loses strictly against the corresponding admitted proposal. | The coordinates outside the block distinguish all admitted proposals (`block_iff`). |
| This holds for every proper block. | Each single coordinate distinguishes all admitted proposals (`proper_iff`). |
| No further coordinate has to be held fixed to settle the outcome. | At most one outcome is admitted (`unconditional`). |

For the middle result, take a block omitting only one coordinate. Conversely, a proper block always leaves at least one coordinate untouched. These results hold for arbitrary index sets. They do not guarantee feasible rivals. The following example has them.

**A favorable case for feedback.** Take two roles, a law and a state, each indexed by the same set of possible values. Admit every combination to the comparison. Let the fixed criterion give matching pairs a higher rank than mismatches. This is our simplest measure of fit. Neither the shared indexing nor the formula is attributed to Langan. Given the law, there is a unique strictly best state. Given the state, there is a unique strictly best law. For any two different values, however, there are two equally good complete pairs (`fit_proper`, `fit_open`). The law in one pair explains that state relative to that law. It does not say why this entire pair obtains. An act that constitutes the pair might count as its explanation under E.2. Strict preference between the pairs would still be absent.

### Which independence matters?

Suppose admitted histories differ in an agent’s act. Exchange just that act between them.

- If both exchanges are **feasible**, strict local contrast forces a reversal (`reversal`). The first act wins in its context, and the second wins in its own. A context-independent strict ordering of the two acts cannot supply both comparisons.
- If every exchange must itself remain **admitted**, strict local contrast holds exactly when the act never varies among admitted histories (`independent_iff`). With differing values, the exchange supplies a second admitted result against the very same remainder.
- Diagram 13 also speaks of agents maximizing their **own** utilities. If the same personal ranking of the two acts applies in both settings and each is available in both, optimizing it in both ways implies a personal tie (`fixed_local`). Langan need not assume a context-independent personal ranking. A reversal in whole-history value alone says nothing about which personal ranking was used.

This explains why recombining proposals freely and independently changing one feature of a **completed** solution are different claims. [Phase 23](Authorship.md) already grants a veto that can change an event. The present test asks which further changes would have to accompany it.

### Which other facts can supply the reason?

So far a reason could use every other coordinate. Now fix a relation R. Each coordinate i can use just the values of specified coordinates j with R(i,j). Require strict contrast for each i given these values. Exclude i from its own list when a separate reason is wanted.

For any two admitted histories, mark exactly their differing coordinates. Each marked i must have a marked supplier j. Otherwise i would have the same givens in both histories (`changes`). This has two consequences.

1. If the supplier relation is well-founded, there is at most one admitted history (`well_founded`). Any nonempty set of differences would have one with no supplier inside that set. Treating all reasons this way is an extra condition. Langan allows reciprocal determination.
2. For binary facts, we can tell **exactly** when knowing a set C of coordinates always fixes a target t under these constraints. C must intersect every set containing t in which each member has a supplier in the set (`fixes_iff`). This is a statement about all menus obeying the constraints, with the prediction made within each menu.

The converse needs a single standard that really allows alternatives. Given a missed set D, give a higher rank for satisfying the following simultaneous equations. Outside D every fact is off. Inside D a fact is on exactly when some permitted supplier in D is on. Every binary assignment is feasible. All off and exactly D on both maximize (`supported_model`, `top_reward`). The equations fix each fact given its suppliers. The two completions agree on C and differ at t. D determines the equations for this construction. This proves possibility for the allowed dependencies. It says nothing about which equations operate in reality. If self-use is allowed everywhere, the single target can supply itself and the prediction guarantee becomes correspondingly weak.

### Independent checks and corrections

The [enumerator](contrast_check.py) assigns each of eight three-bit proposals one of four labels, infeasible or rank 0, 1 or 2. It excludes the all-infeasible assignment. For every nonempty block it directly compares proposals and independently projects the admitted histories onto the untouched bits. It checks exact maxima and then repeats the criterion admitting all proposals within one rank of the maximum.

| Under exact maximization | Labeled assignments |
| --- | ---: |
| Total | 65,535 |
| Unique best | 18,528 |
| Strict for every single coordinate | 33,636 |
| Strict for every proper block | 21,704 |
| Multiple best, strict for every proper block | 3,176 |
| Same, with every proposal feasible | 260 |

Among the 15,108 ties strict on single coordinates, 4,774 retain feasibility under all single exchanges and zero retain optimality under all of them. The relaxed test found 784 cases with multiple admitted proposals strict on every proper block. In 520 of these, the admitted set grew. These are counts of labeled rankings with repetitions of order types, not probabilities.

The reviewer independently counted by the sets of maximizers. For example, in the 260 cases there must be two opposite bit strings. There are four such pairs. With all proposals feasible, the six others can each take one lower score if the maximum is 1, or two lower scores if it is 2. This gives 4 × (1 + 64) = 260. Review also separated independent substitution before and after selection and identified the tie-break limitation.

## Findings

| Judgment | Assessment |
| --- | --- |
| Source fidelity | The sources join local freedom, reciprocal law and state formation, and a global tendency. A common ranking, retention of all ties and strict reasons for contingent differences are added tests. The tutorial narrows the necessity claim to essential structure. |
| Mathematical validity | Strict reasons conditional on every proper complement can coexist with joint alternatives. If one variable part is independently replaceable among admitted results, strict contrast for it fails. The supplier criterion specifies exactly when the observations suffice in all tested binary models. |
| Philosophical justification | The account can grant each part a genuine conditional rationale without deciding the entire contrast. Requiring a well-founded order of reasons or a decisive preference for a complete history would rule out the strong freedom tested. Neither is compelled by the passages. |
| Empirical adequacy | No actual feasible swaps, common utility comparison or intervention on a regenerated law are derived. The reversal would be a necessary pattern if such comparisons became available. |

**Change to the audit.** [Phase 27](Reflection.md) left open whether explanations are always available. We now grant strict structural reasons for every proper part and identify how far that can go. A jointly open choice survives. This removes a proposed incompatibility under conditional explanation. It leaves the [Phase 20](Existence.md) question about the whole and the [Phase 23](Authorship.md) question of who directs the choice open.

**Next decision.** The [attributed Q and A, PDF p. 184][qa] invokes compensation for local failures. If the rest can change to preserve the global aim, does an act still make a difference to what the whole can achieve? Distinguish preserving a requirement from preserving the best attainable value.

## Reproduce

See the [setup](../README.md#reproduce-the-evidence), [report](../CTMU-Contrast.pdf) and [log](../verification.txt). This study adds 16 Lean theorem declarations. Run from the repository root.

```sh
lean studies/Contrast.lean
python3 -B studies/contrast_check.py
python3 verify.py
```

[geddes]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=195
[die]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=291
[qa]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=184
[e2]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=9
[whole]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=15
[agency]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=20
[will]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11413s
[cross]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=6
[local]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=36
[fit]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=44
[joint]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=25
[prob]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=28
[tutorial]: https://megafoundation.substack.com/p/teleologic-evolution
