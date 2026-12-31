# Phase 19 — Does an invariant law leave the outcome open?

## Claim and decision

**[Choice and self-identification](../GOALS.md).** In [*The Metaformal System*, pp. 218–219][meta], Langan associates the invariance of the primary operator with the underdetermination of elementary states and interactions by primary information. [Phase 18](Life.md) needed a stronger condition. Two admissible histories must agree on the relevant global **and** elementary inputs and differ in result. Does invariance supply it?

- If a symmetry warranted by the theory forces such alternatives even after all constraints are applied, the case for needing a further source of information gains an independent premise.
- If invariant rules can settle every result once the inputs are fixed, distinguish the missing condition from an independent assertion that the world admits alternatives. Check whether that assertion itself has the required scope.

## Source fidelity

| Premise | Source and locator | Status | What changes if weakened |
| --- | --- | --- | --- |
| The primary operator is invariant with respect to elementary operators. Primary information leaves elementary states and interactions underdetermined. | [2018, pp. 218–219][meta] | Both stated | Constancy of one description allows variation in another input. |
| An intermediate level resolves deficits of the primary and tertiary levels. | [2019, pp. 282–284][levels] | Stated | Separate deficits could disappear when information is combined. |
| The law, cause and effect are coupled, with feedback across time. | [2019, pp. 287–291][qmm] | Stated | Local alternatives might fail to extend to complete histories. |
| Several futures can fit one present under given constraints. Each new state is selected from an uncountable range under a common form. | [Essay, note 42][essay] and [2020, p. 485][range] | Stated with different scopes | Possible descriptions need not be distinct results at the same full input. |
| Compare genuinely distinct outcomes at fixed inputs. Test transformations of inputs and outcomes, and which constraints on the whole history preserve them. | Audit reconstruction | Added | A change of notation alone cannot supply a rival. |

We grant the strongest reading on which the proposed alternative states are genuine possibilities. We will distinguish a direct commitment to branching from an argument deriving it from invariance. [Phase 10](Explanation.md) studied a different question about selecting an explanation under symmetry.

## Evidence and objections

**Answer.** A common rule can give a unique result for every input. But suppose the only eligible results are A and B. If exchanging A and B leaves the input unchanged and takes every valid solution to another valid solution, neither can be the sole answer. Now allow C as well, leaving C unchanged under the exchange. The same symmetry permits a rule that always chooses C. The decisive issue is what the symmetry does to **each eligible result at the same input**.

### What must agree between alternatives?

Take an event in an admissible history h. Let i = (P, E) contain the primary and elementary information in the [Phase 18 test](CausalDeficit.lean). E here is the earlier T. We rename it because Langan also uses T for the terminal display, which can include the result itself. Neither input includes the result by stipulation. This separation concerns what information each source contributes, with no assumption that causes all precede their effects.

Let R(i, z) mean that **some complete admissible history** with input i gives result z. Histories must respect any feedback between past and future. Take Y to consist of results distinguished by the theory, identifying descriptions that differ only by a change of names. If the question concerns an event, two futures that agree on that event and differ only later count as one result for this test.

In [Continuations.lean](Continuations.lean), `alternatives_iff` proves that a rival to h in the sense of Phase 18 exists exactly when two distinct results extend to complete histories at h's input. At least one of the two must differ from the result of h. This is a translation of the requirement. It becomes a defense of the missing premise only with an independent reason for the alternatives.

### Reading Langan at full strength

[Note 42 of *Cheating the Millennium*][essay] allows multiple futures consistent with one present under given constraints. [*The Reality Self-Simulation Principle*, p. 485][range] goes further. It describes each selection as drawing on an uncountable range of possible next states. Grant that two of these differ in the relevant result, both can occur in complete solutions, and all primary and elementary contributions agree across them. **On that reading Langan supplies the joint gap directly.** There is no need to derive it from invariance. Two suffice even if the full range is much larger.

The independent reviewer identified two reasons why what counts as an input matters here.

1. [The 2020 paper, pp. 483–484][processing] puts tertiary elements in both processing and display stages. Two identical displays might conceal a difference in elementary processing. Conversely, processing might be completely determined by the displayed state and primary information. The distinction between stages alone settles neither question.
2. [*Introduction to Quantum Metamechanics*, pp. 289–290][law] couples the law to the cause and effect and describes its regeneration for each event. Holding a law fixed when the process itself produces that law could amount to holding part of the solution fixed. We therefore allow the law to vary inside a complete history unless an argument establishes it as independent information available to the primary or elementary level.

**Why test both readings?** Adding a rule to the input can remove alternatives. Forgetting it preserves any gap already present (`forget_law`). For any state space with at least two elements, allow all updates that undo themselves when applied twice. At a given present state, any target can be reached by exchanging it with the present state, or doing nothing for the same target. Thus every result is possible at every present state. Given the state and rule together the answer is unique (`every_result`, `varying_law`). This works even for uncountably many states. It tests the inference from a large range to a gap under more detailed inputs. It would be inappropriate to require this additional input for a law that is itself being selected.

**Can the size of the range do the work?** Yes, under a separate bound. Suppose every result extends somewhere and there is no injection of the result set into the full input set. Then some input admits distinct results (`range_forces_some_gap`). Otherwise, choosing a witnessing input for each result gives the forbidden injection. Uncountably many distinct results and only countably many inputs would suffice. The passages above supply no such input bound. And one gap somewhere cannot establish one in every history.

### What invariance can prove

[Invariance.lean](Invariance.lean) tests a stronger interpretation of invariance. We supply paired transformations of inputs and results, with identity, composition and reversal. A transformation preserves R when it takes each allowed pair (i, z) to an allowed pair (g i, g z). The [2018 passage][meta] gives no specific family of transformations of this kind. A single primary description shared by many instantiations would already be invariant in a weaker sense.

- **Moving the input too.** The rule “copy the input” respects any simultaneous permutation of the input and result. Each input still has a unique answer. Primary information can stay constant throughout while elementary information changes.
- **Moving a genuine result at fixed input.** If R(i, z) and a preserving transformation fixes i but takes z to a different result, both extend at i (`moved`). A mere relabeling leaves the result in Y unchanged.
- **Respecting feedback.** A sufficient test is to transform the rest of each history, including any generated law, so that every joint constraint remains satisfied (`lift_history`). That uniform transformation is stronger than required. Existence of some completion of each transformed pair suffices. Symmetry of a preliminary list can disappear if a further constraint rules out one member of a pair.

There are two different questions. Does R already allow two results? Would it **have to** allow at least two even if further conditions narrowed R while respecting every symmetry? For the second question assume R is preserved and every input has at least one eligible result. A refinement may remove pairs anywhere, provided that it keeps both properties. It can also leave R unchanged.

> **Exact test at one input** (`robust_iff`). Every such refinement leaves at least two results at i if and only if **each eligible result at i is moved by some symmetry fixing i**. Different results may require different symmetries.

For sufficiency, take any retained result. Its moved partner must be retained too. For necessity, suppose a result is fixed by every symmetry fixing i. Keep just that result there. At any input reachable from i, keep its transformed image. Two ways of getting there agree because reversing one and following the other gives a transformation fixing i (`transport`). Keep R elsewhere. This gives a refinement respecting symmetry everywhere (`narrow_total`, `narrow_preserved`).

> **Exact test across all inputs** (`selector_iff`). A single deterministic rule choosing allowed results and respecting every symmetry exists exactly when each input has an eligible result fixed by all symmetries fixing that input.

One direction follows by applying the rule at an unchanged input. For the other, choose one representative per set of mutually reachable inputs and transport a fixed result from there. The general proof uses classical choice. It supplies no algorithm or physical decision process.

**Limit raised in review.** These converses allow every total symmetry-preserving refinement. A theory could impose additional restrictions on which refinements are expressible as laws. The sufficient condition survives that restriction. The necessity direction may then fail. In particular, the possibility of choosing C under symmetry alone does not establish that the CTMU would permit choosing only C. And R can already branch even if a symmetric deterministic refinement exists.

[Phase 10](Explanation.md) asked when symmetry forces a selected **set of resources** to include everything. Here a deterministic rule must choose **one result**. The set {A, B} survives an exchange even though neither member does. Confusing the two tasks would reverse the import of the example.

### Independent finite check

[The Python check](invariance_check.py) uses three labelled inputs and three distinguished results. It tries all 36 pairs of generating permutations, including the identity and pairs that generate the same group. For each generator it enumerates preserved total relations and all their preserved total refinements directly. Separately it computes fixed results from simultaneous powers of the generator. It also asks whether any of the 27 candidate functions works globally for each relation.

| Quantity | Count |
| --- | ---: |
| Generator and relation pairs | 828 |
| Pairs with a chosen refinement, including equality | 9,324 |
| Input cases, three per pair | 2,484 |
| Already single | 1,008 |
| Multiple, with a refinement to one at that input | 1,290 |
| Multiple in every refinement | 186 |
| Pairs admitting a single rule across all inputs | 694 |

The reviewer independently recovered the counts by decomposing permutations into cycles. The script records the counting formulas and checks the totals. These counts cover cyclic actions at this size. They have no probabilistic interpretation. The Lean results allow arbitrary types and families satisfying the stated laws.

## Findings

| Judgment | Answer |
| --- | --- |
| Source fidelity | Langan states underdetermination by primary information and separately describes many possible next states. Reading the latter at fixed complete inputs after feedback grants the required alternatives. The transformations and refinement tests are our additions. |
| Mathematical validity | Invariance of the primary description alone is insufficient. Lean proves the precise conditions for symmetry to force alternatives at an input and for a deterministic choice to respect symmetry everywhere. |
| Philosophical justification | The cited passages supply no specific transformation that preserves all the constraints and moves a genuine result while keeping all primary and elementary information fixed. A direct commitment to alternatives remains available. Its scope carries the burden. |
| Empirical adequacy | This is a test of implication. No preparation that holds the proposed inputs fixed, measurable transformation or competing outcome distribution follows from it. Generic recognition and intelligent agency remain distinct claims. |

**Change to the audit.** [Phase 18](Life.md) now has a precise sufficient condition for its missing premise and a stronger textual defense from p. 485. Its conclusion remains conditional. Grant adequate resolution, exhaustive classification into three levels and complete coverage of the other levels by P and E. A joint gap then requires a secondary distinction at that event. The [2019 paper, pp. 283–284][levels] describes at least three levels and [p. 290][law] allows primary or secondary participation or both. Exhaustiveness and a secondary contribution at every event require care. For a necessary contribution somewhere in every history, at least one such event per history would suffice. A record could still copy the outcome. The argument has yet to establish that a conscious local agent caused it.

**Next decision.** Stop extending the symmetry examples. Return to [self-explanation](ExplanationSources.md). Even granting real alternatives and internal agents who resolve them, what independently requires an adequate explanation of why the whole exists? See [the handoff](../AGENTS.md).

## Reproduce

See the [four-page report](../CTMU-Invariance.pdf), [setup](../README.md#reproduce-the-evidence) and [verification log](../verification.txt). From the repository root run

```sh
lean studies/Invariance.lean
lean studies/Continuations.lean
python3 studies/invariance_check.py
python3 verify.py
```

[meta]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=12
[levels]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=18
[qmm]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=23
[law]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=25
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[processing]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18
[range]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=20
