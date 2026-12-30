# Can a self-selecting system explain its rules?

**Phase 11 · Verdict.** A rule can determine its entire domain, supply a measure of fit and select one best law–state pair. Even knowing the domain, every fit measurement and the unique winner can leave the rule unidentified. In a three-code reconstruction, 36 inequivalent rules force the same full domain and survive all nine measurements. They disagree even about the winning law's action on itself.

This answers one question raised by [phase 10](Explanation.md). Returning a unique answer to an explanatory question and determining the operation that supplied it are separate achievements. For the short version see the [four-page report](../CTMU-Telic.pdf). For the author’s argument, see the [primary passages](TelicSources.md).

## What does the source require?

Langan asks that we explain how the alternatives and selector arise (2002, p. 55, note 35). He identifies existence with active self-selection (p. 42), describes the joint determination of laws and states (pp. 6–7 and 36), and links generalized utility to reducing their aggregate mismatch (p. 44). In *The Art of Knowing* he argues from meaningful choice to a scale internal to reality. The 2020 account claims uniqueness for the general structure while allowing many possible next states.

Grant that selection is active, internal and simultaneous. Grant exact optimization for this test, which goes beyond the tendency described on p. 35. Does the selected system determine the operation that generates it? We work with three readings. The first gives one rule several jobs. The others isolate feedback and comparison. These are our translations. The papers do not specify the small tables, the measure of fit or the order assumptions used here.

## 1. Give one rule all three jobs

A code can serve as an operator or an input. Write a · b for the output of applying a to b. The ambient vocabulary X is {0, 1, 2}. A proposed domain D must be nonempty and satisfy

> D = {a · b | a and b belong to D}.

Every allowed application stays inside D, and each member must actually arise as an output from D. This permits circular support without any distinguished first event. The empty set always satisfies the equation. Requiring something to exist is an explicit premise. The equation alone cannot exclude the empty domain.

Here are two complete rules. Read each triple as the outputs for inputs 0, 1, 2 in that order.

| Operator | Rule A | Rule B | Inputs preserved under both |
| --- | --- | --- | --- |
| 0 | **1**, 1, 2 | **2**, 1, 2 | 1 and 2 |
| 1 | 0, 2, 0 | 0, 2, 0 | 0 |
| 2 | 1, 0, 0 | 1, 0, 0 | None |

**Both rules force D = X.** Pick any member of a proposed nonempty domain. Applying available codes to one another gives all three within two rounds. For instance, under B starting from 0 produces 2, then 2 · 0 produces 1. All three codes also appear as outputs. This is a mathematical check on sets. It assumes no external clock.

**Both rules generate exactly the same measurements.** As one reading of law–state fit, reward a law for preserving its proposed state, the state for preserving the law when roles reverse, and the law for preserving inputs across the domain. Let F(a,b) be 1 if a · b = b and 0 otherwise. Our score for law a and state b is

> p F(a,b) + q F(b,a) + r ∑ₓ F(a,x).

The same formula and weights apply everywhere. All three components come from the same matrix F. The third counts the preserved inputs in a row, including b. Giving extra weight to the designated state is optional. When p = q, the first two terms together treat the roles symmetrically. The third favors a law with wider coverage. The choice to reward preservation, the extra role for coverage and the ambient application format are supplied by the investigators. A theory of change might instead reward transition to a *different* state.

| Pair (law, state) | State preserved | Law preserved | Coverage | Total at unit weights |
| --- | ---: | ---: | ---: | ---: |
| **(0, 1)** | 1 | 1 | 2 | **4** |
| (0, 2) | 1 | 0 | 2 | 3 |
| (1, 0) | 1 | 1 | 1 | 3 |
| (0, 0) | 0 | 0 | 2 | 2 |
| Other five | | | | At most 1 |

**Both choose (0, 1) uniquely.** That pair reaches the maximum in each component. Every rival loses on at least one. For nonnegative integer weights, Lean proves the pair wins outright exactly when q and r are positive. If q vanishes, (0, 2) ties. If r vanishes, (1, 0) ties. Even with p = 0 the other two tests suffice. This gives the precise contribution of the asymmetric coverage premise.

**The two structures disagree about the selected law.** Does it produce the selected state when applied to itself? A answers yes. B answers no. In A the three self-applications produce three different codes. In B they produce only two. Renaming cannot change that count. This is a structural distinction, with a possible test inside the model if the operation can be probed. No physical experiment follows without a link from codes and applications to observables.

### How many rivals survive?

The [exhaustive check](telic_domains.py) starts with all 3⁹ = 19,683 total binary operations. Each entry of F that equals 1 fixes an output, while each zero leaves two choices. The displayed matrix therefore allows 2⁶ = 64 operations. Its row totals 2, 1, 0 distinguish the codes, so any renaming between those 64 must be the identity.

| Among the 64 sharing all nine measurements | Total | 0 · 0 = 1 | 0 · 0 = 2 |
| --- | ---: | ---: | ---: |
| Only nonempty exact domain is X | 36 | 14 | 22 |
| Also require distinct, nonconstant rows and distinct, nonconstant columns | 28 | 14 | 14 |
| Require a three-cycle on the diagonal, independently of the row and column test | 16 | 8 | 8 |

Even specifying every diagonal output in either three-cycle leaves eight possible tables. None of the 36 is associative or commutative. Imposing either property eliminates this family entirely. An argument for imposing one would have to explain why the relevant operation has that property and exhibit a surviving model. The three-cycle test allows both answers even though repeated self-application alone now generates the entire domain from every code.

The loss of information has a precise cause. F records whether an input is preserved. When it changes, F omits where it goes. Any comparison computed solely from F and D inherits that limitation, even a common, exact, fully specified comparison. A more informative measure could distinguish these rules.

[Lean proof](TelicGeneration.lean) · See `Rivals.forced`, `identical`, `dominates`, `weight_test`, `different_self_application` and `no_renaming`. Lean checks the two tables and arbitrary natural weights. Python counts the larger family.

## 2. When is the domain determined?

For **any finite nonempty vocabulary and any total binary operation**, the full vocabulary is the only nonempty exact domain if and only if every single code generates every code under repeated application. This criterion concerns the full domain. Some operations have just one solution that is smaller.

To see why, any exact domain is closed under application. If every singleton generates everything, no smaller nonempty domain can be closed. Conversely, suppose a singleton generates a proper subset. Starting with that closed subset, replace it by all outputs of pairs in it. The result stays nonempty by totality and can only shrink by closure and monotonicity. Finiteness guarantees stabilization at a proper nonempty exact domain. The same descent from X establishes existence. See `Total.core` and `Total.only_full_iff`.

Finiteness matters. On the integers define a · b = min(a,b) + 1. The output set is always the original set shifted up by one. Only the entire integer line is nonempty and invariant under that shift. Still, no finite construction starting at zero reaches −1. Lean checks this in `Total.infinite_limit`.

| Nonempty exact domains | Labeled operations | Up to renaming |
| --- | ---: | ---: |
| Just one singleton | 189 | 32 |
| Just one two-code set | 384 | 64 |
| Just X | 3,888 | 654 |
| Several, including X | 14,262 | 2,420 |
| Several, excluding X | 960 | 160 |

Of the 654 classes forcing X, 20 commute. The function in [the enumeration](telic_domains.py) named `examples` changes a single off-diagonal output to break commutativity while leaving a generating three-cycle intact. Counts classify mathematical possibilities. They imply no probability distribution over realities.

### Exact support versus construction from a starting point

For a general production relation, allow seeds as unconditional outputs. The least exact set consists precisely of finite derivations from seeds. If every non-seed has a justification using two items of strictly lower natural rank, the exact set equals the least one. Without seeds this reading produces nothing. The simultaneous reading can still produce nonempty solutions. Neither reading equates unbound telesis with an empty set.

For a concrete sensitivity check, take codes s, u and v. Set u · s = v, v · s = u and every other output to s. With no seeds, {s} and {s, u, v} are both exact. Under the common order v > u > s, their respective winners are s and v. Permit one more production, s · s → u, keeping s · s → s as well. Requiring closure under every permitted production now forces the full set and the winner v. Replacing the old production also forces it. This is a sensitivity test. Choosing the enlarged relation because it delivers v would beg the question.

[Lean proof](TelicGeneration.lean) · See `built_exact`, `least`, `no_seed_no_build`, `ranked_exact`, `classify`, `extended_exists`, `extension_forces_full` and `different_choices`.

## 3. Can feedback select a context?

In this separate reconstruction a context c contains a menu of feasible histories and a ranking. A history h returns a whole context R(h). At equilibrium, h is best among the histories feasible under c and R(h) = c. A history can represent an entire trajectory. The test accommodates simultaneous determination.

[Lean](TelicEquilibrium.lean) proves that any map f from contexts to contexts can be realized as this feedback step. Use the contexts themselves as histories, make every one feasible, give one point to f(c) and zero to the rest, and set R to the identity. Every context then has a unique response. A swap has no fixed point. Identity fixes everything. A map fixing 0 and swapping 1 and 2 has exactly one equilibrium and a cycle elsewhere. This construction deliberately puts the desired response into the scores. It diagnoses how little the bare format restricts.

### A sufficient condition that allows ties

On two finite chains of contexts and histories, assume each menu is inhabited. Impose three conditions on the inputs, all testable before looking for an equilibrium.

1. If c ≤ d and k ≤ h, and h is feasible at c while k is feasible at d, each is also feasible in the other context.
2. For these pairs, the score advantage of h over k at d is at least its advantage at c.
3. Returning a context preserves the order of histories.

Then an equilibrium exists. Start at the bottom context, choose its lowest best history, return its context and repeat. From the top, do the same with the highest best history. On n+1 contexts, after n steps the two results bound every equilibrium context and are themselves equilibrium contexts. They coincide exactly when there is one such context. Several histories can still return it. Iterations compute bounds without imposing a direction of physical time. See `Problem.equilibrium_exists` and `Problem.uniqueContext_iff_extremes`.

The [independent review](telic_review.py) enumerates 576 two-context, two-history problems with inhabited menus, binary scores including off-menu entries and arbitrary return maps. Of 273 meeting all conditions, 224 have one equilibrium context and 49 have two. Violating just the first, second or third condition leaves respectively 13 of 99, 1 of 15 or 25 of 91 with no equilibrium. Dropping nonemptiness also permits failure. Each restriction contributes to this guarantee. Individual systems can succeed while violating it. The sources do not establish these particular orders or inequalities.

### When the generated rules actually change

[The three-state search](telic_search.py) lets each proposed history h return a row with a menu D, a law f from D to D and a strict ranking on D. A proposal succeeds if it tops the entire menu and f(h) = h. The latter adds stationarity under a law held fixed. The first condition alone is the earlier equilibrium test when contexts are rows. If the law always stays feasible and never lowers score, a unique best history must be stationary (`Problem.law_equilibrium_iff`). Otherwise filtering for stationarity before ranking changes the question. For each h, 62 of 186 rows rank h first, 22 rank it first and leave it stationary, and 44 rank it first among stationary candidates.

| Proposed h | Allowed states | One step from 0, 1, 2 | Preference | Accepted |
| --- | --- | --- | --- | --- |
| 0 | 0, 1 | 0, 0, outside | 0 > 1 | Yes |
| 1 | 0, 1, 2 | 2, 1, 1 | 1 > 2 > 0 | Yes |
| 2 | 0, 1, 2 | 1, 1, 1 | 1 > 0 > 2 | No |

Holding each row fixed, every allowed start reaches its best state within two steps. Rows 0 and 1 still give different predictions. A sensor bright at 0 and 1 is bright at both equilibria. Reset the state to 0 without changing the row. The first law sends it to 0, the second to 2. Only the first stays bright. The difference survives all renamings when the reset and sensor move with the labels. Regenerating a row on reset would be a different intervention.

The search has three two-element menus and one three-element menu. Counting functions and strict rankings gives 3 × 4 × 2 + 27 × 6 = 186 rows, hence 6,434,856 labeled tables. The log reports those counts and counts under simultaneous renaming of histories, inputs and outputs. The following table gives the latter. Columns count accepted proposals in one table.

| Tables up to renaming | None | One | Two | Three |
| --- | ---: | ---: | ---: | ---: |
| All | 735,212 | 295,856 | 39,688 | 1,782 |
| Changing menus, laws and rankings, improving moves | 1,309 | 2,174 | 1,610 | 383 |
| Also every allowed start reaches the row’s best state | 81 | 129 | 101 | 25 |

The last two rows require every proposal to be on its own menu, a menu change, a change of law on a common input, and a preference reversal on a common pair. Every move to a different state must strictly improve the ranking. Renamings identify tables. They do not merge proposals within a table. In those two rows every table has six distinct renamings, so no nonidentity renaming fixes the whole table.

## 4. Does a common utility settle it?

**Sometimes.** Impose one strict ranking on all three histories and let each menu inherit it. Keep self-feasibility, improving moves and convergence. Allow identical menus or laws. This is a different family since preferences cannot reverse. For each of six orders, 48 of 64 labeled tables have one equilibrium and 16 have two. The overall top history always wins on its own menu and stays there. A second can win on a smaller menu. Comparing all equilibrium histories using that shared ranking always picks the overall top. The operation selecting the menus can still vary.

The review gives an especially strict control. Both generators use scores (2, 1, 0), identical menus, identity return and all three order conditions. Both have the same unique winning row 0. Away from equilibrium, they exchange a law that takes 2 directly to 0 with one taking it through 1. A probe at row 1 distinguishes them. If only realized equilibrium observations count, that probe is unavailable. The joint example in §1 makes the distinction on self-application of the winning code itself.

**Local ranking data alone leave the global comparison open.** In [TelicUtility.lean](TelicUtility.lean), fix which pairs qualify, including any feedback test based only on local rankings. Adding a constant to each context’s scores preserves every within-context comparison and tie. If admissible scores lie between 0 and M, add M+1 only to a chosen context with a best candidate. Exactly its best candidates now win across all contexts. See `offset_preserves`, `same_feedback` and `can_favor`. Absolute scores that constrain eligibility can invalidate the construction. Fixing a common zero blocks these offsets, though independent changes of unit can still reverse a comparison. A fully specified shared scale rules out both maneuvers. A single strictly increasing transformation shared by all contexts preserves the global winners (`common_scale`).

**A shared goal can leave its measurement open.** Model two sources of mismatch with smaller values preferred. Compare A = (0, 3) with B = (2, 2). Adding the deviations favors A by 3 to 4. Adding their squares favors B by 8 to 9. With weights (1, 2) the linear totals tie. With (1, 3) B wins. Lean proves that one candidate is at least as good for every strictly positive integer weighting exactly when it is no worse in either coordinate (`robust_iff`). These are proposed measures of discrepancy. The separate ethical proposal to sum utility over agents still requires comparable contributions and a specified population.

## What would change the verdict?

The strongest surviving reading is that the CTMU seeks an invariant structure common to many realizations. The two tables in §1 could both realize such a structure. Both also presuppose a common way of applying codes. Giving operators a place inside the domain leaves the interpretation of application as a mathematical input. The counterexample bears on any claim that internal generation, reciprocal preservation and optimal fit alone determine the underlying application law. It leaves the full theory open.

The next test is whether an independently stated principle of identification or self-application requires an observable beyond preservation. Specify which applications are meaningful, what makes two results distinguishable and which transformations count as relabelings. Derive a constraint from the primary texts before applying it to the 36 candidates. Record whether it excludes every candidate, forces a common result or leaves rivals. Simply demanding that the winning law produce the winning state on self-application would assume the disputed outcome.

## Reproduce

The [runner](../verify.py) includes all three new Lean files and three Python programs. From the repository root, run the following for phase 11 alone. The Python programs use the standard library. The [complete log](../verification.txt) includes dependencies for every new theorem. The Lean results are conditional on the definitions and hypotheses in their statements.

```sh
lean studies/TelicGeneration.lean
lean studies/TelicEquilibrium.lean
lean studies/TelicUtility.lean
python3 studies/telic_domains.py
python3 studies/telic_search.py
python3 studies/telic_review.py
```
