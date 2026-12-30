# When does the whole explain itself?

**Phase 10 · Explanatory adequacy**
[Primary passages and rival readings](ExplanationSources.md) · [Short report](../CTMU-Explanation.pdf) · [Full run](../verification.txt)

**Finding.** We found conditional derivations of Langan’s equation. We did not find a derivation of the explanatory adequacy of reality from the weaker closure and identification claims in the passages reviewed. The most promising positive result concerns symmetry. It gives a specific operation a reason to return the whole even when a part could supply the same answer. Its premises concern the structure of the system and how the operation behaves across inputs. Whether the result explains why that system exists remains a further question.

In [2017, E.2, pp. 321–322](https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=9), Langan writes **E(L) = L**. Here L is the global language, and E the operation of seeking an explanation. L also plays the role of the operation itself. We examine both a function that returns a ground and a process that includes its own implementation. These are alternative reconstructions. We never assume that every metaphysical explanation must be minimal, deterministic, or representable as a collection of records.

## 1. Is the answer available? Which answer is returned?

Imagine two archives, A and B. Each contains an identical complete account of the same event. Suppose either can be consulted alone. An explanation can be fully internal to the pair while using just A. What should a request for the explanation return?

| Reading of the request | Correct result in this example |
| --- | --- |
| Give a sufficient collection | A, B or both |
| Give one inclusion-minimal collection | A or B |
| Return all resources involved in at least one minimal collection | Both |
| Return only resources present in every minimal collection | Neither |

The last operation can return an empty collection that fails to answer the question. The third can return the whole even though every resource is individually dispensable. [Symmetry.lean](Symmetry.lean) proves the union and intersection claims in `duplicate_records`. The two copies represent a case of redundancy. Their contents are stipulated to isolate the effect of selection.

Now let A(g,x) say that g adequately explains x. A sound selector E returns such a ground for each target. In [Adequacy.lean](Adequacy.lean) the relation initially permits missing answers and multiple answers. If every target has some adequate ground, then

- **Some** sound selector fixes L exactly when A(L,L).
- **Every** sound selector fixes L exactly when L is the sole adequate ground for L.
- If every ground for L lies within L, the second condition is equivalent to the whole itself being inclusion-minimal among adequate grounds.

A single distinguished E can fix L without uniqueness. The existence of mathematical selectors can rely on classical choice. The theorems do not supply a physical or computable selection procedure. Totality prevents the inference that every selector fixes L merely because none exists. A local witness at L can exist even if other targets have no answers.

**The generous reading.** If g is an adequate internal resource and enlarging an adequate collection always preserves sufficiency, the whole suffices. This is natural when extra records may be ignored. It is questionable for an exact reason where irrelevant additions matter. Restrict the enlargement principle to the one destination L and, given an internal witness, it becomes equivalent to A(L,L) (`extension_iff`). A general rule with a justification that applies elsewhere has different evidential value.

**Repeated explanation.** Ordinary idempotence means E(E(x)) = E(x). Every selected output must then explain itself. Under transitivity of adequacy and given at least one working idempotent selector, g can be chosen at L exactly when it explains both L and itself. Without transitivity a third target might require L as its only answer, forcing E(L) = L despite the availability of a self-explaining part. See `idempotent_pick_iff`, `idempotent_range` and `forced_without_transitivity`. This condition on repeated application differs from Langan’s own use of *inductive idempotence* for E.2.

## 2. Test the information in the answer

[Support.lean](Support.lean) replaces a bare adequacy label with a test. Fix candidate alternatives, a list of essential questions and internal records. A collection **settles** a question if any two alternatives that agree on those records give the same answer. A **cover** settles every listed question. The actual law and the source of that law can be different questions.

Here is an example where the information appears only in combination. Let x and y describe two observations, r identify the governing rule, and z be an auxiliary bit. Vary all four bits independently. A records x, y and z. B records x, y and whether z equals r. Both archives settle x and y. Neither can determine r on its own. Together they recover r by comparing their last bits, with agreement indicating r = 1. No essential question belongs exclusively to A or exclusively to B. Both are still indispensable. See the 16 alternatives in [adequacy.py](adequacy.py).

The contrast with two other cases matters. If A stores x and B stores y, the entire archive misses r. If A already stores x, y and r, it suffices alone. Internal location stays the same. The information changes. And knowing r still says nothing about why the selection mechanism itself exists.

### Removing a resource and its dependents

Suppose using a resource in a complete account requires including its prerequisites. A collection is **closed** if it includes them all. Define an adequate collection to be a closed cover. Assume only that extra resources preserve coverage. Extra resources might introduce new prerequisites, so closure itself need not survive enlargement.

For each resource i, remove i and every resource that needs it, directly or through a chain. Call the remainder Avoid(i). It is closed. Any closed collection omitting i lies inside it, since otherwise following the prerequisites would lead back to i.

> **Exact test.** The whole is the unique adequate collection if and only if it covers all questions and every Avoid(i) fails to cover them.

If the remainder still covers, a proper adequate collection survives. Conversely, any adequate collection omitting i would make that remainder cover by monotonicity. The proof works for infinite resource sets as well. On the records reading one can exhibit a lost answer for each i by giving two alternatives that agree on all surviving records yet disagree on that answer. See `unique_iff_deletion` and `unique_iff_contrasts`. The theorem does not require computing or comparing all subsets.

**Where does adequacy enter?** An account exists exactly when the full collection covers. Each question can have a different witness, and answers can then be pooled. Allowing the entire collection as the witness for every question makes that condition equivalent to coverage. Evidence would be a construction of those answers from stated resources. The [earlier rank proof](Grounding.lean) gives one conditional method of transferring independently verified answers.

**Strong connectivity.** If each source ultimately requires every other, every nonempty closed collection is the whole. This forces uniqueness when there is coverage and answers require a nonempty collection. A connected network can still fail to identify its own rule (`rules_hidden`). Conversely, independent bits can force both records to be used with no dependency edges at all (`no_edges_needed`). Requiring all resources to share a grammar is weaker than proving that any account using one must use all the others.

## 3. A positive derivation without unique adequacy

The [2002 paper, note 33](https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=55) appeals to symmetry in mutual definition. Here is a precise strengthening proposed for this audit. Represent the whole L by the collection of all resources. Treat both programs and inputs as collections. Write run(p,x) for the output of program p on input x and E(x) for run(L,x).

1. For each pair of resources there is an allowed symmetry carrying the first to the second. The relevant structure must stay intact. This does not require every permutation to be allowed.
2. Moving the program and input together moves the output in the same way, for **every** program and input. This law is called equivariance.
3. Running L on L returns a nonempty collection.

**Proof.** Pick one resource in the output. Move it to any other resource by an allowed symmetry. Both program and input are the whole, so the move leaves each unchanged. By equivariance, the moved resource also belongs to the original output. Every resource is therefore in the output, giving E(L) = L.

[Symmetry.lean](Symmetry.lean) proves this as `fixed`. It supplies a consistent example, tests each premise by removal and proves that fixing L alone does not imply the general equivariance law. If one asks for invariance **only** at the disputed input, that condition is equivalent to the desired equation given the other two premises. This is why the scope of the general principle matters.

**Objection.** A rule and a data record may share one language while serving different functions. When symmetries cannot exchange them, a proper subset of resources can remain invariant. With duplicate records, requiring a deterministic symmetric answer and one minimal basis makes the requirements incompatible. An outcome chosen at random could be symmetric in distribution while selecting just one copy each time. The proof concerns a deterministic operation on sets. It establishes the shape of its output. Calling that output an explanation requires a separate account of soundness.

## 4. What does it mean for the operation to return itself?

[Identification.lean](Identification.lean) uses an application operation on codes. A single code L can occupy the program and input positions. The evaluation law still has to be supplied. Three bridges deserve separate treatment.

- **A trace of the process.** If each result contains the entire implementing program, run(L,L) contains L. If that result is internal to L, antisymmetry of containment gives equality. This is plausible for an exhaustive process description. A short answer can omit the resources used to obtain it. At L alone the missing containment direction is equivalent to the target under the stated order assumptions.
- **Recovery of distinctions.** Suppose equal output profiles imply equal input profiles. Repeating explanation on L leaves the output profile unchanged. Applying the first condition to L and E(L) shows that they have the same profile. Literal code equality needs an identity criterion. A code with a functional bit and a disposable tag can lose its tag while preserving every modeled behavior as program and input. Applying both laws globally is equivalent to identity on all profiles. This is a strong premise bundle.
- **Exclusion of denial.** Grant that every expressible case satisfies a thesis. The conclusion transfers to every candidate case if each has an expressible representative and the thesis depends only on the shared features. In a toy version of E.4, the language bit and percept determine each other under either a direct or reversed pairing. With labels fixed, seeing only the percept does not establish which pairing operates. Reading both does. Without fixed label meanings the reversal might simply rename the values. This example tests a form of argument, not a claim that Langan chooses one bit convention.

The first two bridges address a typed analogue of the three roles in E.2. The third tests the reasoning about global syntax in E.4–6. Merely requiring every possible refutation to have an expressible refutation is equivalent to universal truth once all expressible cases are granted to satisfy the thesis (`refuter_iff`). A proof that every denial uses some logic would still need to identify what further structure that fact commits the speaker to.

## 5. Independent checks and the remaining question

The finite programs check exact counts and fail on any discrepancy. Each enumeration has its own domain. Counts describe logical possibilities within those bounds and carry no probabilistic meaning.

| Program and search space | Results |
| --- | --- |
| [adequacy.py](adequacy.py) · Two sources, three questions, 125 monotone tables including 64 additive tables | 80 tables cover both local questions. Of those, 16 leave the rule unanswered. Of the 64 covering all three, 49 require both sources before imposing prerequisites. |
| Same tables × four directed prerequisite graphs | Of 500 cases, 244 have no adequate account, 225 force the whole and 31 allow a proper account. |
| [review_adequacy.py](review_adequacy.py) · Three candidates, 512 relations, 27 functions per relation | 343 relations admit a sound selector. 256 allow an idempotent one. The simpler range criterion without transitivity fails in 16 of those 256. |
| Same independent program · 64 graphs, three resources and two questions with 19 monotone tables each | Of 23,104 cases, 2,368 have no adequate account, 13,508 force the whole and 7,228 allow a proper account. The program computes the largest omission both by union and by repeated deletion. |

Both resource enumerations assume the empty collection settles nothing. In the general records theorem a constant answer can be known with no records. The Lean files report logical dependencies. Some use classical choice or extensionality. The new files contain no postulated axioms or unfinished proofs. The modeling assumptions appear as hypotheses and definitions. See [verification.txt](../verification.txt) and [instructions](../README.md#reproduce-the-evidence).

**Most useful next challenge.** Specify a generative rule, the domain over which it acts and the comparisons that would distinguish it from rivals. Justify their admissibility without presupposing that the chosen rule is actual. Then show that the proposed internal resources answer why that rule and domain obtain. [Langan’s own note 35](ExplanationSources.md) sets this higher standard. Identifying a rule within a fixed menu leaves the origin of the menu open. Any downstream argument that requires this stronger self-explanation remains conditional on that step.
