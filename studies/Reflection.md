# Phase 27 — How much of its own truth can a growing language recognize?

## Claim and decision

**[C2 and self-explanation](../GOALS.md).** [Langan 2018, p. 225][arc] addresses limits on a theory that identifies reality, and [the interview at 3:25:34][growth] appeals to generating axioms. If a coherent account of self-recognition can answer every relevant question internally by extending its resources, deductive limits alone give less reason to doubt that account. If a decisive question remains unanswered even as the language grows, identify exactly which demand must be relaxed. The earlier [Gödel–Scott comparison](../baseline/README.md#gödel-and-scott-as-a-comparison-case) tests a different argument.

## Source fidelity

| Claim or distinction | Basis | Status | Limit |
| --- | --- | --- | --- |
| New axioms can be generated. | [Interview, 3:25:34–3:27:10][growth] | Grant genuine growth | A theorem about one fixed finite list is insufficient. |
| Self-negating constructions may lack realization. | [Interview, 1:23:08–1:24:53][liar] | Strong defense to test | Excluding a truth claim is different from excluding a physical event. |
| Identification can be required without a decision about every sentence. | [2017, E.2][e2] and [2018, p. 225][arc] | Charitable option | We need to say which questions matter to explanation. |

Test the strongest safe reading. Successive levels may describe earlier levels and incorporate further truths. Ask what follows for the union, and distinguish an external truth assignment, an internal predicate, an effective proof procedure and an explanation. Do not assume that the CTMU contains its own unrestricted truth predicate.

## Evidence and objections

**Refinement from the primary texts.** [C2](C2-C3.md) allowed a gap despite stable classification. The new question is whether reflection itself fills the gap. A sharper test emerged from [2017, pp. 323–326][subset]. Even a timeless system could face a problem if every property can be packaged as a single member of its own domain of application. We test this before introducing stages, since Langan explicitly denies that the steps on p. 324 are a temporal construction.

### What is supposed to be complete?

- [2002, pp. 14–15][three] calls for a syntax covering recognizable content and distinguishes this from completeness. The [Super Scholar interview, question on work in progress][super] explicitly rules out an exhaustive theory. [2002, p. 24][mu] rejects open-ended type stratification as a sufficient account of closure. Langan also disclaims the interpretation of multiplex unity as a procedure guaranteed to terminate on consistency alone.
- In [2017, p. 322][e2] an idealized object language of physics receives truth values in a metalanguage. By [pp. 326–327][trial] the distribution of logic is supposed to verify the whole, which plays all three explanatory roles. There is a substantial claim here even if the project never answers every question.
- [2018, p. 217][own] includes the written description and the reader inside the very reality being described. [Page 225][arc] appeals to the intelligibility of objections to defend M against apparent limits from Gödel and Tarski. [2020, p. 478][state] gives a concrete reading. Operators communicate and their reports answer to their actual states. We grant accurate reports. An object can be both the reporter and the reported object.
- The [interview on the liar][liar] distinguishes contemplating a sentence from physically realizing its content. The [attributed 2001 draft, PDF pp. 75–78][draft] goes further. After considering an attempted refutation it explicitly forbids the liar’s form of reference. It distinguishes higher proofs from lower ones and allows a higher proof to fail. We checked the compilation, not an original issue of the draft. We do not assume a sentence can freely assert its own falsity.

**Extra assumptions to test.** Let U be the relevant objects, L the attributes, and A(a,x) the application of attribute a to object x. Page 323 speaks of an intension for any given subset of U. E.4 on p. 325 requires operators in U to make attributions. E.5–6 allow higher couplings. “Given” could restrict the subsets, and U here concerns replicable perceptions. Neither claim by itself says an operator, supplied with no further attribute, can stand for a particular subset on **every** input in U. The following test makes that extra step explicit.

### The missing property and two ways to recover it

[Lean](Reflection.lean) uses R(p,x) for acceptance of x by p, with the same meaning of acceptance across all inputs. A *row* is the property an operator recognizes when supplied only with x. This is a test of extensions. It grants all the resources that might be needed to implement the relation.

1. **Single members.** Consider the property D(x) that x fails to accept itself. If some p recognized D on all inputs, R(p,p) would hold exactly when it did not hold. So D is missing from the rows (`omitted`). If L supplies every subset, at least one of its attributes lacks such a representative (`gap`). Only D needs to be available. This argument works without a time bound, a computer, a numbering of U or a sentence about its own truth. Even a collective process encoded as a member would encounter it.
2. **Supplied attributes.** On any inhabited U, take L to be all predicates on U. Let an operator given a and x apply a to x. Every attribute can now be applied, even to the applying participant. Choose one fixed attribute per participant and we lose coverage again (`supplied`). This is a semantic model. The operators get the predicate as an argument. No account of its origin or computation follows.
3. **Joint restrictions.** Revisit [Phase 26](Enforcement.md) with a different constraint. Keep each operator’s test fixed. Change only which tests are required to pass, allowing arbitrary selections, even empty or infinite ones. Every subset is obtainable **exactly when** each object has some test rejecting just that object (`stacked_iff`). To exclude a single object, some participating test must exclude it while admitting all others. Conversely, exclude the unwanted objects one by one. Taking R(p,x) to mean x differs from p works on any U (`collective`). Here D is the whole domain, realized by selecting no tests. In other cases the selection can encode the full target. This construction gives a distributed representation while leaving the source of the selection open.

The diagonal is relative to R. If a selection is packaged as one new internal object, with a new application relation and an enlarged input domain, the missing property for **that** relation has to be considered anew. A restriction to meaningful properties can be coherent. It owes a reason for retaining the questions required by the theory and excluding the problematic combinations.

### How much can growth accomplish?

A level can answer every earlier diagonal question. Begin with *any* base relation B on objects. Give each object a level numbered by a natural number. On a strictly earlier input, let the reader report the opposite of that input’s base self-acceptance. On other inputs keep the base relation. The input’s own self-acceptance is preserved. Every question in this hierarchy receives a correct answer at **every** strictly later level (`earlier`, `later`). There is no level answering all of them. Each subject eventually lies below a reader, and each reader itself becomes a subject. This is a model of overlapping semantic scopes. It grants access to B and makes no claim to reproduce Langan’s full account of closure.

**One process for the union.** Suppose the question Q(e) means **there is no stage at which e outputs YES on e**. A growing body of reasoning issues affirmative certificates for such claims. Let C(e) mean it ever certifies Q(e). It may use new axioms at any stages. The test adds three premises.

- The question about p belongs to the required scope.
- Some p in that scope represents the combined certification behavior. For each e, p outputs YES on e at some stage if and only if C(e). The two times can differ.
- Every issued certificate is correct.

Then **Q(p) is true and never certified** (`unanswered`, `growing`). If p ever said YES on p, the process would have certified its silence incorrectly. Thus p never says YES on p, and a certificate would itself have forced such a YES. Only the correspondence and soundness at p are used. The process need never know its own index. Adding Q(p) correctly in some *other* theory is quite possible. Any new combined process with the same commitments faces its own question.

Removing self-coverage avoids this contradiction (`restricted`), without making arbitrary answers correct. A relation that rejects every input misses every true silence question even about others. Without representation an external predicate can simply give Q its correct value on every input. Without soundness one could certify everything. Classifying the question as intelligible or assigning it a truth value does not require issuing the certificate.

**Boundary with established logic.** The [standard results, sections 1–2 and 4.1][sep] distinguish effective axiomatization from merely having countably many axioms. A consistent effectively axiomatized theory extending Robinson arithmetic remains incomplete even if it enumerates new axioms forever. The relevant Tarski obstruction concerns a truth predicate satisfying every required equivalence within a sufficiently rich system. We prove neither theorem here. Our direct diagonal uses explicit behavioral representation instead. Langan grants the relevance of incompleteness in [the interview][growth]. We found no argument that his growth has the effective form just described or that his theory has to certify every Q. We also found no basis for treating growth by itself as a way around these conditional limits.

### What if answers can change?

There is a real gain. Add one observer to **any** family of YES histories while preserving every old process on every old input. When asked Q(e), it starts with a provisional YES. Thereafter it says YES exactly while e has never said YES on e at a previous step. Assume access to those earlier outputs. This is an extension of the family, without a promise that the family originally included such an observer.

- If e is silent, the answer remains YES. Otherwise it becomes permanently NO immediately after the first YES. This includes the new observer itself. On itself the unique history is **YES once, then NO forever**. That first YES falsifies the initial guess. The final answer is correct (`preserves`, `monitor`, `self_delay`, `converges`).
- Asking about failure to settle permanently on YES raises the requirement again. Replace “ever says YES” with “eventually always says YES” in the representation and soundness premises. The same argument shows the new failure question about the representative is true without an eventual affirmative answer (`higher`). Oscillation counts as failure to settle on YES. It does not count as settling on NO. The previous observer targeted a different question.
- When can a YES about silence be irrevocable? Consider any class of traces containing complete silence. Let the test see just the trace through the current step, with no additional identifying information. **A sound test that eventually certifies every silent trace exists exactly when there is a common deadline for first YES on every nonsilent trace** (`certificate_iff`). Necessity follows by taking the time the test certifies silence on the all-silent input. A later first YES would have the very same prefix. For sufficiency, wait until the deadline. This characterizes existence of a test without assuming an effective way to find the deadline. Allowing arbitrarily late first events rules it out (`no_cutoff`). The truth of silence at every finite cutoff jointly implies silence forever (`all_cutoffs`).

**Review correction.** Our initial monitor evaluated the current bit as well as the past. That works as an external operation on histories. The reviewer pointed out that putting this rule inside its own domain would require the initial answer to negate itself. The final construction delays the observation by one step. All predicates in these proofs have ordinary mathematical semantics. Executing the monitor requires actual access to decidable observations. The stage model tests a reading of the interview. It imposes no physical clock on the 2017 account.

### Does the universe have to know every truth?

**A stronger objection located during review.** In the [exchange with Marc Geddes, PDF pp. 194–195][geddes], Langan distinguishes what humans can know from the universe’s knowledge of itself. At the latter level he equates knowledge with truth. This is stronger evidence for exhaustive self-knowledge than the public interview about an incomplete human theory might suggest. These are different bearers of knowledge. The compilation attributes the exchange to Langan and Geddes. We could not independently verify the original exchange.

Grant the stronger claim. An actual complete history determines whether any particular event ever occurs. Truth about the history can be identified with the history’s content in this sense. Treating the whole as its own knower need not mean that for each such fact there is a member of the history that certifies it. If knowledge instead requires those certificates through a represented channel, the diagonal question above becomes decisive **if admitted**. This is where the reading of p. 217 matters. The inclusion of the describer as an object gives no general rule for converting every higher description into a same-level test.

Geddes also asks directly what guarantees an explanation at all. Langan identifies explanation with structure in that usage. He argues that fully specifying relations requires accounting for why they hold one way rather than another, including higher-order relations. He takes the absolute inexplicability of a required higher-order component to imply its nonexistence. Losing essential structure would destroy identity and stable functioning.

That is a genuine answer under the proposed definition. It also locates the disputed premise. Suppose the relation “g adequately explains fact f” has a determinate truth value for **every** pair. Its entire extension can be specified even if there is one actual f for which every proposed g fails. Adding the requirement that each actual f has a successful g excludes that case immediately. Why would the absence of such a witness destroy the identity of f? If an adequate g is already a constituent of f, the requirement follows from this account of identity. The passage does not independently establish that account for the existence of the whole process. [Phase 20](Existence.md) already granted an active world selecting among alternatives. A larger table of truth values would not answer this objection.

### Independent checks

The [Python check](reflection_check.py) enumerates all square acceptance relations of sizes one through four. It computes every intersection and tests the criterion in `stacked_iff`. Exactly 1, 2, 6 and 24 relations respectively realize all targets by intersections. The opposite of self-acceptance is missing as a row in every case.

For growth the check uses four binary positions and a return from the fourth to any position. The 64 encodings include duplicate infinite histories. Following the combined state until it repeats evaluates the entire eventual behavior of this finite family. Results are counts of encodings, never estimates of likelihood.

| Test | Result |
| --- | --- |
| Individual histories | 15 settle on YES, 15 on NO and 34 oscillate. Four of the steady NO histories are silent throughout. |
| Earlier cutoff questions | Every answer about a completed prefix was correct at each tested stage from 0 through 8. |
| Delayed monitor | All 64 converge. The initial YES is wrong in 60. Three encodings describe the same unique self-history. |
| 4,096 subject and answer pairs | 480 pairs give exact affirmative certification of silence. None of the 3,616 pairs matching on ever issuing YES do. |
| Same pairs, question about failure to settle on YES | 960 pairs give the right settled answer. None of the 2,626 pairs matching on eventual permanent YES do. |

The pair checks impose equality only of the relevant output property. They do not establish that a theory represents its own method. A known bound of four positions would itself permit waiting four observations to certify silence. The impossibility for arbitrary late arrivals comes from Lean. The independent reviewer reran all 21 declarations and cross-checked the counts using the common period of the possible cycles, including the change from 28 initially mistaken guesses without delay to 60 with delay.

## Findings

| Judgment | Assessment |
| --- | --- |
| Source fidelity | The papers support semantic self-description, application of attributes and higher levels. The attributed dialogue suggests exhaustive knowledge for the universe. Same-level representation of every property and irreversible certification of each absence are stronger audit assumptions. |
| Mathematical validity | Exact recognition by single members omits a specific property. Supplied parameters, collections and higher readers can restore coverage in different senses. A revising observer can settle all silence questions including its own. That does not extend to the corresponding question about its own stabilization. |
| Philosophical justification | Intelligibility can require meaningful state reports while leaving these stronger demands open. Calling a complete structure its own explanation is intelligible. The argument for requiring a successful reason for every fact still rests on an account of identity that includes those reasons. |
| Empirical adequacy | No physical observer with the required access or experimental discriminator is derived. Convergence alone supplies no finite signal that a positive answer is final. |

**Change to the audit.** A blanket Gödel objection would overreach. So would treating the generation of new axioms as an unrestricted solution. The positive self-observation result sharpens [C2](C2-C3.md). The question of explanatory adequacy in [Phase 20](Existence.md) remains open, and no criterion for [felt unity](Perspective.md) follows from successful self-report.

**Next decision.** Close the diagonal branch unless a source independently requires the disputed range and form of certification. The question worth reopening is whether, on grounds independent of explanatory completeness, an actual structure would lose its identity if even one fact lacked an adequate contrastive reason. Distinguish determining whether such a reason exists from producing it.

## Reproduce

See the [setup](../README.md#reproduce-the-evidence), [report](../CTMU-Reflection.pdf) and [log](../verification.txt). This study adds 21 Lean theorem declarations. Run from the repository root.

```sh
lean studies/Reflection.lean
python3 -B studies/reflection_check.py
python3 verify.py
```

[arc]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=19
[own]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=11
[e2]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=10
[subset]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=11
[trial]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=14
[state]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=13
[super]: https://superscholar.org/interviews/christopher-michael-langan/
[three]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=14
[mu]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=24
[draft]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=75
[geddes]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=194
[sep]: https://plato.stanford.edu/entries/goedel-incompleteness/
[growth]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=12334s
[liar]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4988s
