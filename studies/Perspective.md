# Phase 21 — Whose experiences does the whole have?

## Claim and decision

**[C4. Consciousness](../GOALS.md).** At [52:05–53:27][eyes] Christopher Langan says that God sees through our eyes. At [3:18:14–3:19:37][inherit] he attributes generic consciousness to every quantum by inheritance from the whole. [The earlier assessment](Analyst.md) left open the step from recognizing inputs to one felt perspective. [Phase 20](Existence.md) granted experiencing participants. Keep them and the global operator.

- If the sources provide an independent basis for a single experiencing subject, revise C4. If they instead take the subject as basic, identify what follows from that starting point.
- If an account can give the whole access through every participant while restricting each participant’s access, isolate which sense of inheritance permits this. That would resolve an apparent tension even if the existence of one felt perspective remains open.

## Source fidelity

| Claim or decision | Evidence | Status | Cost of weakening |
| --- | --- | --- | --- |
| Human perception includes qualitative experience. | [2002, p. 41][human] and [p. 56, note 44][qualia], [2017, p. 323][given] | Starting evidence | A purely behavioral reconstruction would miss what motivates the argument. |
| Reality processes itself. Its operators inherit generic consciousness and use restricted versions of its grammar. | [2002, p. 48][general], [2017, p. 326][global], [2020, pp. 473 and 483–485][program] | Stated | Generic input classification alone would omit reflexive self-modeling. |
| The whole sees through local agents. Local access is limited. | [Interview][eyes], [attributed Q&A, PDF p. 176][qa] | Direct claim and a stronger attributed explanation | Coordination could require only some local information. |
| Treat access as preserving distinctions across admissible histories. Compare the whole, all local perspectives taken together, and what each can discern individually. | Audit interpretation of the transparency claim | Added | Informational access cannot by itself measure what a subject feels. |

The strongest reading starts with a conscious whole. Local minds are its restricted expressions. We will distinguish that direction of dependence from an argument that combines already existing people to create a new mind. We will also test the claim that embedding a local language in a more complete one explains asymmetric access.

## Evidence and objections

### Three different senses of consciousness

1. **There is something it feels like to perceive.** The [2002 classification][human] includes both perceptual qualities and emotions. In [note 44][qualia] Langan includes corresponding terms in reality’s own language (SCSPL) because subjects know these qualities firsthand. He explicitly leaves open whether they reduce to spatiotemporal and logical structure. In [2017][given] he counts qualia among the initial data before inference. A primitive in the current description need not be irreducible in reality.
2. **The system recognizes and models itself.** In [2002][general] he calls unitary reflexivity generalized consciousness, drawing an analogy with neural connectivity. In [2017][global] reflexivity belongs to the whole first. In [2020][restricted] he gives local operators restricted versions of the same grammar, and [defines consciousness][criterion] through coherent self-identification and self-modeling. Grant that capability and the generic conclusion follows by his criterion. Detecting an input alone would be too weak. His [2003 essay][essay] is especially helpful. Note 15 grounds a subjective dimension of reality in the existence of conscious scientists. Note 32 licenses talk of cosmic consciousness to the extent that the processes are functionally analogous.
3. **One subject has the perspectives of many.** At [1:13:16–1:14:21][sentience] he attributes sentience to the Global Operator Descriptor. At [2:37:04–2:37:32][unity] he appeals to the unity we experience in thought when criticizing mechanical accounts. The latter gives evidence about human subjects. Applying the converse to the whole would require an argument that the proposed coherence suffices for felt unity. The [inheritance passage][inherit] instead starts with a global source. If a subject is basic, the live question is how limited perspectives can belong to it.

The most explicit argument I found is in the [collected Q&A on souls and reincarnation][qa]. It reasons from embedding incomplete human cognitive syntax in a complete global syntax to transparency in one direction, restricted access in the other and a parallel view of creation. A [second reproduction][copy] points to a Mega Foundation archive I could not authenticate. Treat this as an attributed argument. The [interview][eyes] independently supports the claim about seeing through local eyes, including the qualification that God waits for decisions. The journal papers support restricted grammar. They need not endorse every inference in the Q&A.

### Does embedding preserve what each subject sees?

**Audit reconstruction.** Compare alternatives such as two histories that differ over who feels pain. Keep the agents and the question fixed. For each history h, let g(h) be the whole’s cognitive state and vᵢ(h) the state of observer i. Include subject and occasion in the question. The local state can include the felt quality itself. Equating g with the entire history by definition would give the whole every distinction for free.

A view **reads** a yes/no question when its answer is constant on histories that the view cannot distinguish. This is an upper bound on information available, with no requirement that a decoder be expressible, efficient or usable at a particular time. A view **covers** another when every pair it confuses is also confused by the other. [Lean](Perspective.lean) proves the following for arbitrary types of histories and observers.

- **Exact criterion.** Coverage is equivalent to inclusion of readable questions (`covers_iff`). For the hard direction, ask whether the second view matches its state on a chosen history.
- **Positive result.** Grant that each translated local question has the same truth value on the global state as on the indexed local state in every history. Then the whole reads each of those questions (`translated_answer`). If the questions separate every pair of different realized local states, the whole covers every local view (`semantic_access`). Indeed, identical global states give identical translated answers, hence identical local answers, hence identical local states. Neither a one-to-one vocabulary map nor extra global words are needed.
- **Scope of the conclusion.** Covering every local view is equivalent to covering their entire indexed tuple (`transparent_iff`). For the tuple to determine the whole in return, any two histories with identical local states everywhere must give the same global state. This further condition excludes any independent global distinction.

**Why the premises matter.** [Langan himself distinguishes syntactic correspondence from semantic accuracy][error]. Even a perfect copy of a language can assign the same global answer in two histories where a local answer differs. A faithful but incomplete vocabulary can capture that someone hurts while omitting which person hurts. Preserve all its truths and the unnamed distinction can still disappear. Conversely, if the views coincide but a translator negates the answer, the whole has access while that translator fails. Separation is also unnecessary for access already supplied by a richer global state. The two assumptions justify access *through the translations*. If “complete” already guarantees the full indexed contents, transparency is part of that premise.

**Strict restriction.** Even adding a genuinely new expression can leave access unchanged. Add a constant truth to the language while retaining the same state (`redundant_extension`). More generally, a missing expression might be recoverable indirectly on all admissible histories. Given transparency, strict loss at i requires exactly a pair of histories with the same local view at i and different global states, by `covers_iff`. A restricted grammar alone supplies no such pair.

### What can each observer read on their own?

[Unity.lean](Unity.lean) asks when compatible assignments fit into one description. Here even a perfect joint description can retain information unavailable to each individual. [Phase 18](Life.md) concerned the need for an observer contribution. We grant the contributors here. Readability across alternatives is distinct from participating in the event itself.

Link two alternatives whenever **some** observer cannot tell them apart. Change observers at each link if necessary. Any question each person can answer independently must have a constant answer along every such path. Conversely, if no path connects two alternatives, membership in the first alternative’s connected component distinguishes them and is readable by everyone (`common_iff`, `separates_iff`). These are comparisons of possible histories. The path describes no communication or sequence of events.

For at least one observer, what everyone can read individually equals what their tuple can read exactly when all local views distinguish the same pairs (`joint_common_iff` and projection). Under transparency, giving each individual every global answer likewise requires each to cover the whole (`global_common_iff`). Thus identical access everywhere conflicts with genuine local limits. Inheriting a capacity to model oneself allows different contents, as the [2002 discussion of distributed rules][rules] and [2020 hierarchy][restricted] suggest.

### Independent check and strongest objection

The [finite check](perspective_check.py) generates every partition of four alternatives and enumerates which of the 16 questions each view answers by selecting sets of observed values. It compares these sets with pairwise confusion and path closure. Each ordered triple consists of a whole and two labeled locals. Of 3,375 triples, 404 give the whole both views, 299 of those keep both individuals strictly limited, and in those 299 cases the tuple recovers the whole in 120 and falls short in 179. Both kinds are possible. The counts have no probabilistic meaning. This tests information relations, leaving translation and subjecthood to separate arguments.

The independent reviewer reran Lean and the enumeration and checked the counts by grouping global partitions by their number k of blocks. For k from 1 to 4 there are 1, 7, 6, 1 global partitions and B(k) = 1, 2, 5, 15 possible coarsenings per local. Weight B(k)² and (B(k)−1)² by those counts to obtain 404 and 299. Group pairs by their joint partition to find the number recovering all k blocks. Subtract from B(k)² the pairs recovering each strictly coarser partition, using the previously computed counts on fewer blocks. This gives 1, 3, 15, 113. Remove 2B(k)−1 cases with an exact local copy and weight as above to obtain 120.

**The reviewer’s strongest objection** is that treating syntax as bare marks ignores note 44. Grant truth preservation even for every quality and grant perfect separation. The whole then retains who felt which pain. That is a real gain over a common grammar. But the truth that Alice feels pain can be preserved with Alice still identified as its subject. What makes her pain also present to a single global subject?

One answer is that Alice already *is* a restricted perspective of this subject. This makes the experience constitutive of the whole on that reading. Its force comes from the identity claim. Even the [attributed exchange on identity][identity] distinguishes qualia from their logical correlates and limits identification to the level at which differences disappear. Equal information at the level of an indexed tuple leaves open how many subjects have it. A distributed mode of awareness need not resemble a human stream or require simultaneous human access. Nothing here rules it out.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | Firsthand qualities enter at the start. Generic consciousness has a functional criterion. The strongest reading proceeds from the whole to restricted local expressions. The detailed embedding argument has weaker provenance. |
| Mathematical validity | Faithful translation of separating questions suffices for global access. Proper inclusion alone fails to establish local loss. Exact joint recovery and surplus global distinctions both coexist with strict limits on each observer. |
| Philosophical justification | Subjective events establish that reality includes experience. Identifying all of them as perspectives of one subject remains a further commitment, even with complete informational access. |
| Empirical adequacy | No different observable outcome for the same local experiences and reports follows here from adding one global bearer. A distinguishing consequence would require a further account of how ownership affects a record. |

**Change to the audit.** [C4](Analyst.md) now has a positive conditional account of seeing through local perspectives. The charge that Langan must construct experience from bare recognition misses his stated starting point. His functional criterion settles the generic usage. The stronger conclusion of a single felt perspective remains open.

**Next decision.** [2002, p. 38][omni] connects self-reading with omniscience. Does this mean access to a completed history or knowing an unsettled decision in advance? Compare the [interview qualification][eyes] with [metasimultaneity][time] before imposing a temporal reading. Stop extending the finite examples.

## Reproduce

From the repository root with the [documented tools](../README.md), run

```sh
lean studies/Perspective.lean
python studies/perspective_check.py
python verify.py
```

The [verification log](../verification.txt) includes all nine theorem dependency reports and the finite counts. Two proofs use Lean’s Quot.sound through function extensionality. No metaphysical premise was added as a Lean axiom.

[human]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=41
[qualia]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=56
[general]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=48
[error]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=19
[rules]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=23
[omni]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=38
[given]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=11
[global]: https://cosmosandhistory.org/index.php/journal/article/download/618/1040/2741#page=14
[program]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=8
[restricted]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18
[criterion]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=20
[qa]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=176
[identity]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=284
[eyes]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3125s
[inherit]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11894s
[sentience]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4396s
[unity]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=9424s
[time]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1451s
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[copy]: https://www.goodmath.org/blog/2011/02/11/another-crank-comes-to-visit-the-cognitive-theoretic-model-of-the-universe/
