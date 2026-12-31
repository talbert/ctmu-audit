# Phase 16 — Does reality have to select itself?

## Claim and decision

**[Closure, self-explanation and choice](../GOALS.md).** In the opening of [*Introduction to SCSPL*, 2002, p. 42][active], Langan argues that passivity would require an external active principle. He identifies the act selecting reality with reality itself. Can he exclude a reality that simply exists, even one containing agents who make distinctions and choices, without assuming that some act selects its existence?

[Phase 11](Telic.md) supplied a rule and asked what it determined. [Phase 15](Denial.md) tested what a challenge commits its speaker to. Neither established why a selector must exist.

- An independent derivation would give the case for self-explanation a new premise. We would still need to decide whether selecting a reality explains its existence and whether the selector has to be the whole.
- If a closed system can meet the independently motivated requirements while its existence goes unselected, we should identify the extra assumption that rules it out. A rival that violates a stronger source commitment tests only the weaker inference.

## Source fidelity

| Claim | Locator | Status | Consequence |
| --- | --- | --- | --- |
| Any real support for existence belongs to reality. | [2002, p. 42][active] and [interview at 25:39][closed] | Stated | Excludes an external source. |
| Existence requires a process distinguishing what is actual from what is not. | [2002, p. 42][active] | Stated, disputed necessity | Requires more than a difference holding. |
| A passive reality would need an outside active principle. | [2002, p. 42][active] | Inference under test | Scope of “passive” matters. |
| The selecting act and the entire reality selected coincide. | [2002, p. 42][active] and [interview at 1:08:28][will] and [1:11:11][creation] | Strong target | An internal process may be only a part. |
| Explain the selector and its domain too. | [2002, p. 55, note 35][note] | Stated test of adequacy | A rule stipulated for a model leaves its origin open. |
| Distinguish recognition, local choice, constituting a whole and accounting for its existence. | Audit distinctions | Added | A claim of identity between these roles needs a reading that supports it. |

On a strong reading the world's existence consists in an atemporal act of distinguishing itself. The selector need never exist earlier than its result. We will grant that reading a positive test and ask which steps it can support independently.

### The best case for Langan

Langan considers the possibility of **no cause** explicitly. A criticism that he simply forgot this alternative would miss the argument.

- [2002, pp. 35–38][primary]. The Telic Principle applies the Metaphysical Autology Principle (MAP) to questions of purpose. Langan distinguishes observer compatibility from generating a universe. His stronger proposal brings laws and states into being together, including the conditions for observation.
- [2002, pp. 42–46][active]. The argument has two parts. A real medium supporting existence would be internal. Further, existence involves a process of distinguishing the actual from the possible. Langan treats wholly passive existence as requiring an outside active counterpart. He identifies the selecting operation with what is selected on grounds of absolute priority. On [p. 45, items 1 and 4][seed], the global grammar Γ appears among its own processors and the seed μ is identified with its generating event. The surrounding discussion links processor, production and product. Page 46 still distinguishes global and local activity.
- [2017, pp. 316–318, especially p. 317][dual]. The same relationship can be read as receiving content through common rules or actively giving it form. On the latter reading the content depends on the formative syntax for its very existence. In [*The One True Ontology*, 2019][later], the opening argument posits an existence-conferring operator. The discussion of active self-identification connects the creation of new states with the identity of ultimate reality.
- [Interview at 1:08:28][will] and [1:11:11][creation]. Langan moves from participation in one’s birth to the universe as an event of self-creation. A demand for a selector existing at an earlier moment would beg the question against his [explicitly precursor-free account][precursor].

**A stronger argument found during source review.** [*Cheating the Millennium*][essay], in the section *The Containment Problem*, contrasts external determination, no cause and intrinsic generation. In the closing paragraphs Langan argues that an uncaused stopping point or a regress without end would undermine complete scientific explanation. He describes self-determination as producing the system, its entities and laws, and denies causal self-containment to the uncaused alternative. In *The Utility (Selection) Problem* he proceeds from closure through self-determination to self-actualization and asks how the system chooses a form. We use the numbering of the January 2025 republication, which dates the essay to 2003.

| Endnote | Why it matters |
| --- | --- |
| 23–24 | Langan ties causal regression to an origin and appeals to mathematical closure to support reflexive self-determination. This motivates the regress test below. |
| 26–27 | The argument that any real influence belongs within reality excludes outside help. The claim that the causal principle accounts for its own origin goes further. |
| 28–29 | The processes can be atemporal. Self-generation of the grammar along with the states is expressly added as a stipulation. |
| 31 | Closure with respect to final causation involves the coincidence of agency, act and product. It is stronger than a restriction on the location of causes. |

In that strong sense, an internally active world lacking a reason for its own existence fails Langan’s standard of self-containment. The question is **what entitles us to that standard**. The following tests separate three readings. The direct argument concerns a selector of existence. The regress argument concerns causes. The generation test concerns the scope of an operation inside a supplied system. We do not silently identify those relations.

## Evidence and objections

### 1. Is an external selector the only alternative?

In [Selection.lean](Selection.lean) fix the target to be the existence of reality. Candidates include possible acts, which could be collective or atemporal. Write I for “some internal act selects this target” and X for “some external act selects it.” Internal and external refer to complementary locations. Multiple acts are allowed.

- **Passive recipient.** If the target is selected and nothing internal selects it, a selecting act must be external (`recipient`). That is valid. The word “recipient” has already supplied an act.
- **No internal selector.** Classically, **(¬I → X) ↔ (I ∨ X)**. In `passivity_cost` the right side is written as existence of a selecting act of either kind. The claim that lack of an internal selector would imply an outside one commits us to there being a selector.
- **Grant closure.** Every real selecting act is internal. Under that assumption **(¬I → X) ↔ I** (`closed_cost`). The reverse holds because I rules out the antecedent. The forward implication needs closure. An outside selector alone would otherwise satisfy the conditional.

**What if the outside principle only supports existence?** Reading it as a selector was our choice. An external medium could play a supporting role without choosing anything. On this reading the conditional taken alone no longer implies a selector. But once closure rules out the external support X, the equivalence of (¬I → X) and I still holds for that reading too (`excluded_support`).

In a case with neither a selector nor outside support, closure holds and the conditional fails. If “passive” instead means **no activity of any sort**, excluding it establishes at most that something happens. A system can contain acts that distinguish alternatives and produce new states without any of those acts selecting whether the system exists. In particular, a detector that switches a light on or off need never choose whether the detector and its rules exist. This analogy separates the targets. It cannot decide whether every instance of recognition also contributes to an overall act of self-creation.

The equivalence locates an assumption. It would be legitimate to defend that assumption from a different argument. Even an adequate internal reason supplied by MAP would need to be shown to be an act of selection.

### 2. Does a complete causal account supply that act?

The opening of [*The Containment Problem*][essay] gives two formulations of a **physical** closure thesis that Langan criticizes. We test their logical content in an arbitrary domain, then ask about the stronger metaphysical reading of note 24.

| Condition on an internal target | What it allows |
| --- | --- |
| All its causes are internal (`Closed`) | There may be none. |
| If it has any cause, at least one is internal (`IfCaused`) | There may be none, or a mixture of internal and external causes. |

The first implies the second. In `mixed`, both candidates cause the sole internal item, but only one is internal. The second holds and the first fails. Neither demands the generation of the domain or its laws. A total operation on a domain already supplies an output for each permitted input. Closure of those outputs within the domain still leaves the existence of the operation open.

**A positive reconstruction.** Start with an internal target R. Follow a causal relation backward any finite number of steps, including zero. We use the same kind of relation at every step. A step indicates dependence and need not indicate an earlier time. Classical Lean proves that at least one of these possibilities holds (`regress`).

1. We can reach an item with no cause.
2. We can reach an item that directly causes itself.
3. There is an infinite path on which consecutive items always differ.

If neither of the first two occurs, each item we reach has a different predecessor. The proof uses classical choice to continue indefinitely. The alternatives can overlap. For instance, allow 0 to cause itself, 1 to cause 0 without having a cause, and 0 and 2 to cause each other. Starting at 0 gives all three.

Exclude the first and third possibilities and assume closure. **Some internal item reachable from R causes itself** (`internal_origin`). Even the weaker closure suffices if we demand causes for every item reachable by internal paths and prohibit endless changes along those paths (`weak_origin`). One can instead allow endless paths elsewhere and supply just one reachable point with no distinct predecessor. If it has a cause, that cause must be itself (`terminal`).

Two qualifications are decisive.

1. Excluding every uncaused point **already requires a cause of R**, since R is reachable in zero steps. What the regress test adds is a reflexive link somewhere. A reflexive link need not explain why the relation or its terms exist.
2. Alternating between two items forever satisfies the third possibility. If we rule out only paths with endlessly many steps and **no repeated item**, then absence of gaps guarantees a reachable cycle (`feedback`). Two items can cause each other without either causing itself (`alternating`). This weaker test respects a form of feedback that the first test excludes.

| Lean witness | Premise removed or conclusion tested | Result |
| --- | --- | --- |
| `uncaused` | Allow a gap | Every positive integer causes itself. Target 0 has no cause. All are internal. |
| `infinite` | Allow endless regress | Each n has the unique internal cause n + 1. No item causes itself. |
| `outsider` | Remove both closure requirements | Only 0 is internal. Item 1 causes everything including itself. There is no internal reflexive source. |
| `proper_source` | Restore all premises | Make every item internal in the previous example. The regress reaches 1, yet 0 does not cause itself. |

The numbers are labels. Designating 0 as the whole asks what follows if the whole is itself a possible target. Nothing in these relations guarantees that a cause can be a selecting agent. A stronger constitutive account could take a mutually supporting group as one process. That requires specifying when the group counts as a single act.


### 3. Can local generation establish global scope?

The [2002 description of Γ and μ, pp. 45–46][seed] motivates a test of how much follows even if we grant a seed that generates itself. This test was added after source review. We ask about **scope**, without assuming that a graph can model the origin of its own rules.

In [Generation.lean](Generation.lean) an arrow from a to b records direct generation. Reaching an item requires a path of at least one arrow. An item reaches itself only through a cycle, including a direct loop. Call an item a *source* for this test if it reaches every item, including itself. Reaching an output can represent a contribution and need not mean that a single input suffices to produce it.

- **Distributed production.** If every item has an incoming internal arrow, the collection of items already generates every item in this sense. A defender may take Γ to be the distributed system. No single node need do all the work. This still assumes the items and the generation relation.
- **One source.** In a nonempty finite system, some source exists exactly when every pair of items, including a repeated item, has a common ancestor. One can combine witnesses two at a time using transitivity of reach (`finite_coverage`, `common_iff`). Finiteness matters. Let each natural number reach every number less than or equal to it. Every pair has a common ancestor, but there is no largest natural number (`infinite_limit`).
- **The designated seed.** Even when some source exists, the seed is a source exactly when it reaches back to each of its ancestors (`seed_iff`). Equivalently, for a seed with a loop, every nonempty group of items omitting the seed must have an incoming arrow from outside that group (`cut_iff`). The outsider here is still inside the system. If anything is unreachable from the seed, the set of all unreachable items violates this test. Conversely a path into any such group must cross into it. This criterion holds on infinite domains too.

**Examples.** Give each item a loop, including the seed 0. Add only the indicated arrows.

| Items | Added generation | Result |
| --- | --- | --- |
| 0, 1, 2 | 0 and 1 each generate 2 | All three reach 2. No one reaches both 0 and 1. Sharing an effect differs from sharing an origin (`no_source`). |
| 0, 1 | 1 generates 0 | Only 1 reaches everything. The seed generates itself without reaching 1. |
| 0, 1, 2 | 0 generates 1 and 1 generates 2 | The seed reaches everything. |
| 0, 1 | Each generates the other | Either item can be a source. |

[selection_check.py](selection_check.py) checks labeled graphs on one through four items, with seed 0 generating itself and every item both producing and produced. All three equivalences were checked by comparing forward paths, reverse paths and incoming arrows to subsets. The last three columns restrict to graphs in which **every** item generates itself directly.

| Items | Graphs | Some source | Seed is a source | All loops | Some source with all loops | Seed is a source with all loops |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 5 | 4 | 3 | 4 | 3 | 2 |
| 3 | 161 | 143 | 105 | 64 | 51 | 32 |
| 4 | 23,045 | 21,786 | 16,875 | 4,096 | 3,614 | 2,432 |

The last row includes 482 all-loop graphs without a common source and another 1,182 with a source other than the seed where the seed itself fails. The examples do not satisfy the full claim that Γ generates its own grammar. Interpreting a graph as an operation of a prior Γ already grants a global process. These are counts of finite relations, with no probability measure over possible realities.

### 4. Can absolute priority establish identity?

[Priority.lean](Priority.lean) grants an actual act selecting the existence of the whole when drawing an existence conclusion. This separate test does not infer such an act from the graphs. Put the whole R and candidate acts in a common type. Let x precede y when y constitutively depends on x. Allow reflexivity and transitivity, including mutual dependence. We interpret absolute priority to mean that R precedes each internal item. Assume every selector of R is internal and precedes R.

Any such selector and R then have **exactly the same predecessors and successors** (`profile_iff`, `selector_profile`). This supports a reading in terms of structural equivalence. Two distinct items can have this same position. There are two positive routes.

1. If no internal item distinct from R can be mutually prior to R, every selector equals R. That local antisymmetry is also necessary to guarantee that R selects under **every** nonempty eligible assignment of the selecting role (`uniform_iff`). Otherwise assign the role to the distinct item alone. This converse depends on allowing singleton assignments.
2. For a **fixed** role, suppose items with identical priority profiles agree on whether they select. Then if any eligible selector exists, R selects (`whole_selects`). Given these assumptions, saying every selector equals R is equivalent to uniqueness of the selector (`each_iff_unique`).

In `distinct_act`, 0 is the whole, 1 is the sole selector, and each precedes the other. Both precede 2, which precedes neither. In `shared_role`, keep that order but let both 0 and 1 select. R now selects without being the only selector. In `separated_case`, rank the three in strict order, with each also preceding itself. Only 0 can select 0. If even 0 is assigned no role, priority alone supplies no selection.

One could instead count each class of mutually prior items as a single identity. That justifies equality at the level of classes. To establish literal identity of the original items one needs a criterion for when two items are one. The seed’s explicit identity with its own production in [item 4][seed] is stronger than merely sharing a position.

### Independent review

A separate reviewer checked the formal statements and the primary passages and reproduced the counts for 23,212 graphs using intersections of sets closed under outgoing arrows. The reviewer emphasized that Langan explicitly rejects calling the uncaused alternative causally self-contained. We have therefore separated that strong position from the two weaker conditional definitions. We also checked the reviewer’s alternative reading of an external principle as a supporting medium. The reviewer pointed out the two-item cycle excluded by the initial termination test. We added the weaker feedback theorem and the alternating example in response. The theoretical disagreement remains whether complete productive sufficiency follows from the nature of existence or is a further demand on an explanation.

## Findings

| Judgment | Assessment |
| --- | --- |
| Source fidelity | The external-principle argument, priority claim, generation of the grammar and seed identity are explicit. Treating selection as one predicate, causes as a relation, scope as reach and priority as a preorder are separate audit reconstructions. |
| Mathematical validity | With closure, the passivity conditional is equivalent to internal selection. Excluding uncaused ends and endless changes yields a reachable self-causing item. The weaker test yields a cycle. Global reach and numerical identity each have additional sufficient conditions. None of these theorems composes the separate interpretations automatically. |
| Philosophical justification | Langan offers an argument from the demands of complete explanation. We found no independent reason that a fully causal account must be available, that any such account involves an act of choice, or that shared priority alone makes the act identical to reality. This leaves self-selection open. |
| Empirical adequacy | The argument concerns requirements for existence. These tests introduce no physical intervention or observable whose distribution differs between the readings. |

**Change to the audit.** [The initial closure result](../baseline/Closure.lean) located hypothetical grounds. We can now identify exactly what the passivity argument adds, prove a conditional result about the regress and distinguish a feedback cycle from direct self-causation. [Phase 11](Telic.md) considered an operation already supplied. [Phase 15](Denial.md) considered the prerequisites of an actual denial. Neither alone licenses moving from local activity to an act choosing the existence of the whole. The verdict on self-explanation is unchanged.

**Next decision.** [*The Utility (Selection) Problem*, notes 31–32][essay] appeals to intrinsic utility to explain why self-configuration occurs. Does the proposed standard exclude any otherwise possible outcome independently of the outcome already selected? Compare [the earlier tests of fit](Telic.md). If the standard is specified only by whichever result obtains, changing example scores cannot help. Stop extending the graphs unless a source supplies a new condition connecting their reach to actual generation.

## Reproduce

With the [tested setup](../README.md#reproduce-the-evidence), run from the repository root. The phase adds 34 Lean theorem declarations and one standard-library Python check. The [full log](../verification.txt) includes earlier phases.

```sh
lean studies/Selection.lean
lean studies/Generation.lean
lean studies/Priority.lean
python3 studies/selection_check.py
python3 verify.py
```

[active]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=42
[note]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=55
[seed]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=45
[primary]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=35
[closed]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1539s
[will]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4108s
[creation]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4271s
[dual]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=5
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[precursor]: https://chrislangan.substack.com/p/how-not-to-hawk-hawking
[later]: https://megafoundation.substack.com/p/faqs-about-reality-chris-langans-ba6
