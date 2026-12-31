# Phase 25 — Does an endless causal regress erase stable distinctions?

## Claim and decision

**[C3 and self-explanation](../GOALS.md).** [Langan 2002, p. 51][open] excludes an infinite open regress because perception and conception require stable informational boundaries. [Phase 16](Selection.md) classified causal paths. [Phase 24](Value.md) left open why an orderly process would have to cause its own existence.

- If stable distinctions force a loop in the causes that sustain them, the regress argument gains independent support. We would still need to check the scope of that loop.
- If an open chain supports stable distinctions even when each local rule selection has an internal supplier under a common update, the argument needs a reason why a regularity in the chain must close it causally.

## Source fidelity

| Premise or distinction | Basis | Status | Cost of changing it |
| --- | --- | --- | --- |
| Perception needs stable boundaries, which require stable syntax. | [2002, p. 51][open] | Grant for this test | A momentary difference might suffice. |
| An open regress lacks the required syntax. | [Same passage][open] | Inference under test | A causal cycle would lose one argument for necessity. |
| Distinguish causes of occurrences, rules that organize them and an explanation of the entire arrangement. | [Phase 16](Selection.md) and [Phase 20](Existence.md) | Audit distinction | Identifying the three would settle part of the question at the outset. |

The strongest alternative takes a shared rule to be an active cause. A fixed rule imposed by a modeler may leave the key regress untouched. Check what the sources require of the rule itself.

## Evidence and objections

### Which regress?

A law can apply twice without either application causing itself. The word *same* can mean the same rule, the same operator applying it, or the very same event. That choice matters to the argument.

1. **Comparisons.** [Diagram 6 and its discussion, pp. 17–18][diagram] require a common medium for expressing a difference, even between laws in force at two places. Grant a single expressive syntax throughout. A series of comparisons that loses every shared standard fails that requirement. The example of recognizing an apple and a cup in the [interview, 36:22–37:08][interview] illustrates what the standard does.
2. **Explanations.** The sequence of reductions on [pp. 32–33][reduction] concerns how far successive theories remain intelligible. The [earlier review](IndependentReview.md) considered a uniform rule for this problem. Here we ask what supplies the things being described, even when one theory describes them all.
3. **Causes.** On [p. 51][open] Langan sets aside an unexplained first mover by assumption and excludes an open regress on grounds of stability. He then considers the objection that observers infer laws from states while laws produce states. His answer relies on the other alternatives having been eliminated. If the open alternative is still available, the need to learn a law from observations does not yet show that the observed state produces the law.

[Note 33, p. 55][note] makes the most important qualification. Mutual definition provides a systemic identity that makes events internally identifiable. Langan puts this relational closure on a different axis from the temporal regress. On that reading an endless history could already be closed in the relevant sense. Calling a sequence temporally infinite does nothing to disprove that claim.

**Interpretation after the initial test.** We therefore separate two questions. Can distinct causal occurrences continue indefinitely while recognizable structure survives? If so, when does recurrence in that structure force a return to a particular bearer? The following tests of recognition and causal contribution are our choices. Langan gives no such formal test in these passages.

### How the argument can succeed

In [Lean](Boundaries.lean), an arrow points from a direct contributor to its effect. A path follows at least one arrow. The order need not be clock time. A *bearer* is an individual counted once in the causal network. Counting an enduring operator once across many acts is a substantive choice of what the individuals are.

**One active rule.** Suppose a single operator R reaches every other individual through causal paths. Then R lies on a cycle **if and only if** R has at least one direct cause (`active_return`). Take any such cause. Either it is R, or R reaches it and its final arrow leads back to R. Conversely any return has a last arrow. The forward route from a cause to a cycle only needs R to reach that particular cause.

Without a cause, a universal source could simply have outgoing arrows. Without reach, an unending chain below supplies every individual without a return. A cycle by itself can leave an unrelated individual untouched. Even the successful deduction allows indirect return, other endless branches and the unanswered question of why the system exists.

**Several bearers.** A different sufficient condition also gives a return. Assign each individual a role. Suppose that

- a nonempty sequence of role dependencies returns to role A,
- every required incoming role dependency is realized at **each** individual of the receiving role (`Supplies`), and
- at least one and only finitely many individuals have role A. All other roles can have infinitely many bearers.

Then some bearer of A lies on a causal cycle (`cycle_of_finite_role`). Start from any bearer of A and trace the role sequence backwards to a bearer of A (`lift_path`). Repeat. Eventually a bearer repeats. Lean proves this by eliminating one bearer at a time, joining paths through it (`finite_return`). The first bearer need never repeat. The source does not impose a finite population of bearers.

A return among individuals projects to a role cycle if every actual arrow respects the role graph. That extra direction is absent from `Supplies`. Finiteness is sufficient here. It is possible to have a return without it. Infinitely many bearers could each have a self-loop. An unused role can have a vacuous paper cycle. If the role sequence never returns, a finite population for a single role tells us little. Merely finding each required arrow somewhere also fails, as the finite check below shows.

### How much structure can survive without return?

**First test.** Take any network of roles. Replace each role x by occurrences (x, n) for all integers n. For every role arrow from a to b put an arrow from (a, n+1) to (b, n) at each layer. Every occurrence has its required suppliers. If every role has an input then there is no first cause. Each arrow strictly lowers the index, so no occurrence can reach itself.

Consider any finite question built from properties of roles, negation, conjunction and three ways to ask whether something exists. We can look among immediate causes, among immediate effects or anywhere in the network. Even arbitrary nesting gives the **same answer** at (x, n) and x (`same_tests`). For a cause choose a witness one layer higher, for an effect one lower and for a global query any layer. In reverse, forget the layer. This proves the result by induction on questions.

For instance, a law can have a state among its causes which in turn has a law among its causes. We can repeat that test to any finite depth. Asking whether we have returned to the very law occurrence where we began needs a way to remember and compare individual identities. The language lacks that operation, counting and direct access to layer numbers. This is a limit on the inference from the specified observations. It puts no such limit on all conceivable observations.

**Second test, added after review.** The first construction treats copies of one role alike. What if every occurrence must be individually identifiable, and the local rule itself must do work? Use a different network. Take the causes of a present observation, with layers numbered by natural numbers. Layer zero has no further effects within the network. There is no boundary in the direction of earlier causes.

Each layer contains a law bit L and a state bit S. The pair one layer deeper supplies both bits. An enabled law copies the incoming state and a disabled law inverts it. The new law is enabled unless both incoming bits are on.

| Deeper pair (L,S) | Pair produced |
| --- | --- |
| 00 | 11 |
| 11 | 01 |
| 01 | 10 |
| 10 | 10 |

Every input gives 10 after three applications. Since each layer has three deeper layers, **the entire history is uniquely fixed at 10**. This assignment also satisfies the equations (`unique_of_reset`, `stable_iff`). No initial pair is chosen.

The independent reviewer caught a weakness in our first update. Changing the local law at the stable input made no difference. We replaced that update with the table above and proved the correspondence between the arrows and single-bit changes (`sensitivity`). At input 10, flipping L alone changes the resulting S. Flipping S alone changes both outputs. These local changes probe the rule. Neither change is a second possible complete history. Any stronger test requiring two admissible histories would need a different argument.

Each occurrence has a cause and no causal return (`site_open`). To identify a particular occurrence, ask its role and whether exactly n steps along effects can end at a site with no further effect. Every arrow drops one layer and both roles have a successor whenever the layer is positive. That finite test picks out just the specified occurrence (`distance_exact`, `identifiable`). It never reads the index. The test length grows with distance. We grant the downstream boundary and the role distinction. We have shown finite definability of each occurrence, leaving open whether any internal agent can perform every test.

The two constructions answer separate objections. The second does **not** preserve the first construction’s equality of observations. The common update and the network are stipulated. Each local choice between copying and inverting has an internal supplier, while the general update still lacks an account of its own origin.

### Does a common syntax already supply the missing cause?

There is a serious case for reading it that way.

- [2002, pp. 5–7][feedback] distinguishes ordinary feedback under protocols from refinement of rules and states together. [Page 47][map] brings in the Metaphysical Autology Principle and M = R. An ordinary network running a supplied protocol cannot by itself satisfy those demands.
- The active reading of shared syntax is explicit in [2017, p. 317][active]. In [E.2, pp. 321–322][e2], distribution at a point means that it conforms to all applicable constraints. Langan treats the syntax as invariant by definition and uses explanatory completeness in identifying reality with its own explanation. [Cheating the Millennium, note 38][enforce] assigns universal logic the job of enforcing consistency. These texts support reading the rule as active. They leave a question about necessity. Could many occurrences obey one constraint without a single causal individual enforcing every instance?
- In [Quantum Metamechanics, pp. 289–290][qmm], Langan requires joint determination of law, medium and content, with the whole relation regenerated for each event. If mutual dependence means that the very same participants causally contribute to each other, return is already among those premises. If it means an entire configuration must satisfy joint conditions, even a unique solution leaves the direction of production open.
- [Reality Self-Simulation, E.11, p. 483][rss] goes further. The same operators alternate processing and display, with a primary operator coordinating them. A model which replaces one operator by many occurrences need not preserve this identity. Grant a primary individual whose causal reach includes its own supplier and the positive proof above applies. The passage describes that architecture. We found no deduction of its necessity from stable distinctions alone.

Thus an *open* series in the sense of losing all common syntax is excluded by the granted condition for recognition. A series open in the sense of never revisiting a causal individual can still meet the structural tests here. The models may count as relationally closed in Langan’s sense. Neither claims to realize his full theory, explain the common medium, or instantiate an observer with felt experience.

### Independent checks and limits

The [Python check](boundaries_check.py) computes sets of neighboring observations and removes nodes lacking suppliers. It does not translate Lean syntax or prove a theorem about infinity.

- All 343 directed graphs on three roles with at least one incoming edge per role were tested with eight binary labelings and one labeling distinguishing all roles, giving 3,087 comparisons. A nine-layer truncation agrees with the original at the center through depth four for questions about labels, causes and effects. At depth five **every** center comparison detects the artificial edge. A global search may see that boundary immediately. Only the unbounded Lean construction covers the global query. Of 2,744 binary cases, 1,896 distinguish all three roles by depth two.
- With two bearers per role, 225 graphs have at least one cross-role edge each way and no within-role edges. Of these, 48 have no cycle. All 81 supplying each bearer have a cycle. This separates a reciprocal description from the premise needed to follow it at every bearer.
- Starting with all four pairs in the table, deleting outputs without remaining suppliers leaves 3, then 2, then 1. A separate bit-flip check recovers exactly L to S, S to L and S to S.

An independent reviewer checked the sources, reran the revised local example and the enumerations, and pressed the distinction between shared structure and identity across acts. The active operator result addresses the strongest objection. Whether universal enforcement follows from comparison remains unsettled.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | Page 51 invokes stability. Note 33 distinguishes relational closure from temporal regress. Later work explicitly gives the primary operator a coordinating role. The audit supplied the tests of recognition, the network and the criterion for an arrow. |
| Mathematical validity | Stable role tests survive an acyclic unfolding. In a separate example, even unique assignment and individual definability coexist with endless ancestry. A supplied universal operator must recur. Complete supply around a role cycle plus finitely many bearers of one occupied role also forces some return. |
| Philosophical justification | A shared basis for comparison has a clear function. The step to one cause acting across all comparisons needs support. A cycle alone does not explain why there is a working system. |
| Empirical adequacy | These are logical tests. No experimental intervention, outcome distribution or criterion for felt awareness follows. |

**Change to the audit.** The feedback theorem in [Phase 16](Selection.md) guarantees a reachable cycle if no reachable point is uncaused and no infinite path back from the target visits only distinct causes. The stability rationale alone does not exclude such infinite paths under the readings tested. We now have independent sufficient conditions for some feedback even with an infinite population. [Phase 20](Existence.md) on adequacy and [Phase 21](Perspective.md) on unity of experience stand.

**Next decision.** Does Langan independently derive one active enforcer from universal conformity? Compare [2017, pp. 317 and 321–322][e2], [note 38][enforce] and [E.11][rss]. Look for an argument that excludes distributed compliance without assuming global self-explanation or the identity of the coordinating operator. If this is part of the proposed ontology from the start, record that and stop this branch.

## Reproduce

See the [setup](../README.md#reproduce-the-evidence), [four-page report](../CTMU-Boundaries.pdf) and [full log](../verification.txt). The new Lean file has 16 theorem declarations. From the repository root run

```sh
lean studies/Boundaries.lean
python3 -B studies/boundaries_check.py
python3 verify.py
```

[feedback]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=5
[diagram]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=17
[reduction]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=32
[map]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=47
[open]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=51
[note]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=55
[interview]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=2182s
[active]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=5
[e2]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=9
[enforce]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[qmm]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=25
[rss]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18
