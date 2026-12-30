# What does self-identification determine?

**Phase 12 · Verdict.** A system can recognize that it is interacting with itself while leaving the result of that interaction undetermined by its recognition tests. The two capabilities come apart in the models below. The primary texts motivate internal recognition and feedback. We found no independent reason in the cited passages to require the specific extra conditions that would force the winning law to produce the winning state when applied to itself.

There is a positive result. Under the three-code assumptions from [phase 11](Telic.md), **one additional yes/no observation** can settle the disputed output. There is also a limit. If the observer can feed results back only as inputs and sees only whether each input changed, two of the rivals remain indistinguishable for any finite number of steps, even when the observer adapts the next test to previous answers.

[Four-page report](../CTMU-Identification.pdf) · [Primary passages and rival readings](IdentificationSources.md) · [Verification log](../verification.txt)

## What the question means

A table specifies the result a · x of using code a as an operator on input x. The three codes are 0, 1, 2. The nine known measurements form the matrix F, where F(a,x) means a · x = x.

| Operator | Preserves 0 | Preserves 1 | Preserves 2 |
| --- | --- | --- | --- |
| 0 | No | Yes | Yes |
| 1 | Yes | No | No |
| 2 | No | No | No |

Phase 11 rewarded preserving the state, preserving the law with their roles exchanged and preserving inputs generally. With all three weights positive, the unique winning law–state pair is (0, 1). The matrix allows 64 tables. In 36 of them the entire vocabulary X is the only **nonempty** domain D for which the set of all products of members of D is exactly D. We start with those 36. The numbers of preserved inputs, 2, 1 and 0, identify the operators. Any simultaneous renaming preserving F must fix all three labels.

The disputed question is **does 0 · 0 equal 1?** Fourteen tables say yes and 22 return 2. Every table already rules out 0. We hold the phase 11 scoring convention fixed to test what identification adds. Langan did not supply this matrix, score or question. The named A and B from phase 11 are only two of the starting tables.

## 1. What is supposed to return itself?

The [source analysis](IdentificationSources.md) gives the argument for each reading. The critical passage is 2017, E.1, pp. 318–319. Langan writes i = i R i = i * i. He says i represents a system and may or may not occur among its elements. His substitution for the generic operation involves two potentially different elements a and b. Elsewhere he distinguishes processing from its displayed result and treats identification as distinguishing something from its complement.

| Proposed translation | Tables retained | What follows |
| --- | ---: | --- |
| Products of the whole give the whole, X · X = X | 36 | Already required by the selection of this family. |
| Some code g represents the whole and g · g = g | 0 | Its singleton would reproduce itself, contrary to the unique full domain. |
| Applying law 0 twice has the same effect as applying it once | 36 | Its first output is 1 or 2 and it fixes both. |
| Every law has this stability | 0 | Operator 2 has no fixed input. Any idempotent map on a nonempty set fixes its outputs. |
| Self-application d(a) = a · a is itself idempotent | 0 | It too would have a fixed point. |

The whole-system reading uses the set of products as the operation on sets. This is stronger than merely requiring closure. It retains each ordinary application on singleton arguments. See [IdentityObservation.lean](IdentityObservation.lean), especially `singleton_lift`, `system_lift_iff` and `fixed_singleton`. We have not derived the processing apparatus from this set operation.

A zero in the table is a conflict between premises. For example, maximum on three ordered codes has a two-sided identity and fixes every self-application. It also has proper exact domains. Outside F, 16 of 3,888 three-code tables with only the full nonempty domain have all their actions idempotent. The [structural checks](identification_search.py) include witnesses and the counts before each filter.

## 2. What can an operator recognize?

Suppose a is known, x is the input in question and the task is to tell whether x = a. The decoder sees the stated record. It must be correct on every input. Unless a common rule is specified, we allow the decoder to be calibrated separately for each table. Requiring the same decoder across several tables is a stronger test. No decoder gets to read the answer x = a directly.

| Available record or rule | Survive | Return 1 | Return 2 | Cycle 120 | Cycle 201 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Output a · x alone, a known | 0 | 0 | 0 | 0 | 0 |
| Reverse output x · a alone, a known | 6 | 2 | 4 | 1 | 1 |
| Both outputs, a known | 24 | 12 | 12 | 6 | 3 |
| Both outputs, a withheld | 18 | 6 | 12 | 3 | 3 |
| Fixed rule that the outputs agree exactly on self | 16 | 5 | 11 | 3 | 3 |
| Output y = a · x and reply x · y, a known | 36 | 14 | 22 | 8 | 8 |

The last two columns restrict the 36 to the two possible three-cycles of the diagonal (0 · 0, 1 · 1, 2 · 2). Each starts with eight tables. The tests are alternatives. The counts are exhaustive within the stated class and carry no probabilities.

**Why the first reading fails.** Let y = 0 · 0. The operator also sends y to y. It therefore gives exactly the same response to itself and to a different input. No further processing of that output alone can recover the distinction. In general a decoder exists exactly when the response to self is unique among the responses at the given operator. See `decoder_iff` and `collision`.

**Why the last reading succeeds.** For each a, consider the possible pairs (y, x · y) as x and the table vary. The pairs seen when x = a never overlap those when x differs from a, even across the 36 tables. A common decoder exists. It still need not identify an arbitrary other input. At a = 1 the reply pair (0, 1) can arise for either 0 or 2. This protocol lets the original input act on the result. A processor that discarded the original input could lack that capability.

**How a choice of extra evidence can determine the answer.** Give the decoder a · x and one additional feature bₐ(x), with the operator known. At operator 0 the decoder succeeds exactly when b₀(0) differs from b₀(0 · 0). This is `feature_iff` in Lean. A bit grouping 0 with 2 and separating 1 thus requires the disputed answer to be 1. Grouping 0 with 1 and separating 2 forces the answer to be 2. Both features can be described using F. Across all operators, attaching the bit F(x,a) leaves ten tables, all returning 1. Attaching the bit “x preserves some input” leaves ten, all returning 2. A claim that recognition is possible still has to specify which information is available.

## 3. Can continued observation reveal the rule?

Take the following two tables from the 36. Each row lists outputs at 0, 1 and 2 respectively.

| Operator | Left | Right |
| --- | --- | --- |
| 0 | **1**, 1, 2 | **2**, 1, 2 |
| 1 | 0, 2, 1 | 0, 2, 1 |
| 2 | 1, 0, 0 | 1, 0, 0 |

We changed the entry at (1, 2) from 0 to 1 in **both** original examples. The change removes a false self-match between 1 and 2. Both new tables pass the uniform test a · x = x · a exactly when a = x. Each generates the full set from any single code. The left diagonal takes three distinct values and the right takes two. No relabeling turns one table into the other.

### If outputs can only become inputs

An observer starts from a chosen code and picks any operator. The observer learns whether that step left the input unchanged. The actual output becomes the next input. The observer can choose the next operator using the entire history of bits. The feedback from this experiment does not include the internal two-way comparison above.

Group inputs into zero and nonzero. In both tables, operator 0 sends everything to a nonzero value, operator 1 preserves the grouping and operator 2 swaps the groups. The preservation bit also depends only on the group and operator. Thus the same observations lead to the same next choice and the same next group. Induction proves equal transcripts at every finite depth, for every such adaptive policy. See `quotient_step` and `same_experiment` in [IdentityObservation.lean](IdentityObservation.lean).

The [executable comparison](identity_probes.py) also computes equivalence across the entire family. Start with all 108 (table, state) pairs in one class. Refine each pair by its three possible bits and the previous classes of its three successors. At stabilization, no further sequence can split a surviving class. To compare tables, use their classes at the same labeled starting states.

| Steps available per experiment | State classes | Table classes, any reset | Classes containing both answers |
| --- | ---: | ---: | ---: |
| 1 | 2 | 1 | 1 |
| 2 | 5 | 15 | 7 |
| 3 | 28 | 33 | 1 |
| 4 | 61 | 33 | 1 |
| 5 | 69 | 33 | 1 |
| 6, unchanged | 69 | 33 | 1 |

The final 33 classes comprise 31 singletons, one pair and one triple. The triple includes the displayed rivals. With the equality test required internally, the 16 survivors still include this pair. If the diagonal must be a three-cycle, its 16 survivors form 14 observational classes and none mixes answers. If resets are restricted to 0 across the full family, 24 classes remain and ten mix answers. These counts concern all permitted experiments taken together. They do not assert that a single run reveals a table.

### If outputs can become operators

Keep the original input x and let the returned code y = a · x act on it. Ask whether y · x = x. For the disputed case, **does (0 · 0) · 0 equal 0?** Only operator 1 preserves 0. An observed yes means 0 · 0 = 1. An observed no means 0 · 0 = 2. Assuming a yes here is logically equivalent to assuming the target under F. Actually obtaining an answer would supply evidence.

More generally the first bit checks whether y = x. The second checks whether y is the unique operator preserving x. That operator differs from x. Two negative answers leave just the third code. Thus six additional binary tests, one at each unknown entry, suffice to recover the entire table given F. Starting with only F and the domain condition, five yes/no answers cannot distinguish 36 tables in the worst case, even adaptively. They have at most 32 answer sequences. See `two_bits`, `known_separates` and `target_iff`.

The two-bit method depends on the matrix and the vocabulary size. The script exhibits two four-code tables sharing all such tests and disagreeing on self-application. With arbitrary reference inputs a wider result holds. If each code has a distinct row of preservation answers, testing a returned code on all reference inputs identifies it. See `rows_iff` and `recover_operation`. The CTMU passages motivate feedback but leave open which of these readouts and interventions a physical observer could use.

## 4. Which extra restrictions force an answer?

These are **exploratory sensitivity tests**. We examined several versions of distinguishability and composition after seeing the tables. An extra requirement earns explanatory force only if it has reasons independent of its outcome. The [structural search](identification_search.py) records each intermediate count, including the original A and B, the two diagonal cycles, the full vocabulary before F and the 64 before the domain filter.

Use four restrictions, all invariant under simultaneous renaming.

| Symbol | Requirement | Meaning |
| --- | --- | --- |
| C | For each fixed input, different operators give different outputs. | One known input and its output identify the operator given the table. |
| D | Different operators have different self-application results. | The diagonal is injective. |
| N | No operator has a constant row. | Every operator responds to some change of input. |
| E | a · x = x · a exactly when x = a. | Equality of the two returns suffices as a common self-test. |

C asks for more than distinct behavior somewhere. N only asks that two inputs give different results somewhere in each row. The sources describe mutual identification. They do not prescribe E as the mechanism. In the following counts 1 and 2 refer to the value of 0 · 0.

| Conditions | Return 1 | Return 2 | Total |
| --- | ---: | ---: | ---: |
| C | 2 | 4 | 6 |
| D | 8 | 8 | 16 |
| N | 14 | 16 | 30 |
| E | 5 | 11 | 16 |
| C and D | 1 | 1 | 2 |
| C and N | 2 | 3 | 5 |
| D and N | 8 | 4 | 12 |
| C and E | 0 | 3 | 3 |
| D and E | 3 | 3 | 6 |
| C, D and N | 1 | 0 | 1 |
| C, D and E | 0 | 1 | 1 |
| All four | 0 | 0 | 0 |

**An exact choice between two rules.** In [IdentificationFork.lean](IdentificationFork.lean), `classify_CD` establishes that F, C and D alone leave exactly two tables. Both force the full domain. Write each row as three digits.

- **112 / 021 / 200** passes N. It fails E because 0 · 2 and 2 · 0 both give 2. Its self-application at 0 returns 1.
- **212 / 000 / 121** passes E. Its middle row ignores its input, so N fails. Its self-application at 0 returns 2.

On that narrowed pair of candidates, requiring N is equivalent to choosing answer 1. Requiring E is equivalent to choosing answer 2. The equivalences are relative to the other assumptions. They reveal exactly where a defense of N or E matters. Taking both leaves an inconsistent set of premises.

There is a short proof that C and E already force 2. Suppose 0 · 0 were 1. Since 1 · 0 = 0, C forces the remaining value 2 · 0 = 2. But 0 · 2 = 2 too. E forbids that agreement for distinct codes. Thus D is needed to select just one table in this branch, while the answer is already forced without it. Theorems `classify_CE`, `without_D`, `without_C` and `alternatives_CN` isolate these dependencies.

### Does internal processing require codes for repeated actions?

For each row function fₐ, demand some available row implement fₐ after itself on every input. Two of the 64 matching tables can do this. One has a proper exact domain. The remaining table is **212 / 000 / 121**. Its first two actions are idempotent and its last action squared equals the first. All three satisfy f³ = f. Thus it already represents every positive iterate of any one action. This additional route to 2 relies on a representation requirement.

Having a way to execute a process twice does not imply that one of the original three codes implements the composite. If we insist the code be a · a, there are zero survivors. Already f₀² = f₀ and all rows are distinct, so the proposed coding would force 0 · 0 = 0. Requiring a code for *every* composition also leaves zero. Only two of all 3,888 operations with unique full domains are closed under arbitrary row composition, and both use only constant actions.

Allow a separate set of actions on the same three states instead. Composing the original actions until no new maps appear gives 5 to 27 maps across the 36 rivals. The minimum is attained only by **212 / 000 / 121**. A minimum-size requirement would therefore favor 2, but it adds a preference for compression. Simply permitting composite actions retains all 36.

## 5. What if laws and states have different types?

In the [typed reconstruction](TypedIdentification.lean), f maps descriptions to states and g maps states to descriptions. A mutual pair satisfies f(d) = s and g(s) = d. This is a proposed reading of mutual definition. The texts also speak at the level of whole languages and universes. Applying those claims pointwise to their members is an extra step.

**Pairs of domains and pairs of elements differ.** A pair of sets A, B is exact if B is the image of A under f and A is the image of B under g. On two truth values, take f to be identity and g to be negation. The only nonempty exact domains are the two full sets. There is no mutual pair of elements. Returning the whole therefore leaves a local issue open.

**A positive result.** Suppose the description round trip g after f is idempotent. Then on exact domains both round trips are identities, and every member belongs to a mutual pair. Uniqueness of the nonempty exact domain pair is now equivalent to uniqueness of the mutual element pair. If both round trips are identities everywhere, every description is paired. Several pairs can coexist. See `both_on_domains`, `unique_domains_iff`, `DomainExamples.swap` and `inverse_many`.

**How can a law act on itself?** If a law acts only on states, it needs a state code q(d) as input. Suppose d and s are paired, g(q(d)) = d, and the action of d fixes s. If q(d) belongs to an exact state domain with the idempotent round trip above, then

> q(d) = f(g(q(d))) = f(d) = s.

The self-application therefore returns s by stationarity. This is `supported_recovery`. The assumptions have already identified the input with the paired state before the action runs. A faithful code outside that domain can be distinct.

The six-state control uses two law labels and three tags per label. Readout ignores the tag. The paired state bears the goal tag and the code bears the input tag. One evaluator changes its own input tag to goal, the other to a third tag. Both are idempotent, retain the law label, fix the goal and agree on every test of which inputs are preserved. They disagree about recovery. Those codes lie outside every exact state image for this pairing. The distinction requires keeping the pairing as part of the model. See `codes_outside` and `edited_rivals`.

For a wider input type, one can instead require that different stationary outputs always have different decoded labels. Along with idempotence, stationarity and conservation of the label this suffices for a faithful code to recover s. If uniqueness of stationary representatives is imposed just in s’s class, it is equivalent under those assumptions to demanding recovery for every input in that class. See `encoded_recovery` and `local_uniqueness_iff`.

## What remains open

There are three distinct successes here. The system can reproduce its domain. An operator can recognize self versus nonself. An observer can sometimes recover the entire operation. None alone establishes why that particular operation must obtain. A line of investigation that takes Langan’s distinction between processing and display seriously is to ask which internal differences can ever affect a displayed state. Before declaring two rules different in the theory's own terms, specify the operations an internal observer is entitled to perform and which differences survive at the display.

## Reproduce

Run [verify.py](../verify.py) at the repository root for the entire project. For phase 12 alone, the Python programs use the standard library. One implementation filters the 19,683 tables by direct set images. The other constructs the 64 from F and tests singleton generation, using the independent characterization proved in phase 11. Lean checks the general results and specified finite witnesses. The enumeration totals come from Python.

```sh
lean studies/IdentityObservation.lean
lean studies/IdentificationFork.lean
lean studies/TypedIdentification.lean
python3 studies/identification_search.py
python3 studies/identity_probes.py
```
