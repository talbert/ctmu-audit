# Phase 22 — Does self-reading imply foreknowledge?

## Claim and decision

**[C5 and choice](../GOALS.md).** In [2002, p. 38][omni] Christopher Langan connects self-reading with omniscience. In the [interview at 50:43–53:27][wait] he distinguishes Newcomb’s predictor from God seeing through our eyes. [Phase 21](Perspective.md) allowed access to every local distinction without a deadline. Does that explain how a choice could be known before it occurs?

- If the theory independently transmits the eventual answer to an earlier state, credit a stronger account of access. Ask what remains open at fixed inputs in [Phase 19](Invariance.md).
- If perfect global access coexists with divergent choices at the same earlier information, restrict the inference. If Langan explicitly limits omniscience, assess the narrower claim instead of imposing an external theological standard.

## Source fidelity

| Premise or definition | Evidence | Status | Consequence of changing it |
| --- | --- | --- | --- |
| Grant full access to actual choices in the whole account. | [2002, p. 38][omni] and [Phase 21](Perspective.md) | Generous reading | General self-modeling could preserve less. |
| Distinguish the order of events from considering them together. | [24:11–25:21][meta] and [1:12:23–1:12:41][eternal] | Stated distinction | Assuming an earlier divine clock would beg the question. |
| Compare decisions at the same available information. | [Phase 13](Observability.md) and [Phase 19](Invariance.md) | Audit test | Varying a hidden prediction can change which alternatives count as alike. |
| Distinguish knowledge of the result from causing it. | [50:43–53:27][wait] | Interpretation | Equating freedom with unpredictability would exclude Langan’s rival reading by definition. |

The strongest rival allows a choice to supply the very fact timelessly known. It need not provide an advance answer inside the history. Test any stronger claim about the predictor separately.

## Evidence and objections

### What Langan actually needs

**The source that changes the reading.** In [*The Art of Knowing*, printed p. 45][acts], Langan explicitly says the universe can provide a possible outcome for every act without needing advance knowledge of the particular act. On [pp. 48–49][designer] he distinguishes the Designer setting the laws from the programmer who might control the person or the box. That power is said to derive from the Designer. He leaves room for advance knowledge. He denies that lawlike provision for actions *requires* it.

This matters for the apparent clash between omniscience and waiting. At [52:05–53:27][wait] Langan rejects a simple block picture, describes seeing through participants and says that God waits for decisions. At [1:12:23–1:12:41][eternal] he places God outside ordinary time. His [program analogy][meta] distinguishes seeing two instructions together from their execution at separate times. A program can contain a conditional instruction before anyone supplies its input. Knowing the instruction alone would leave the branch open.

There is a stronger objection. [2002, p. 7][feedback] proposes communication across time, and [p. 11][future] gives future participants a present role. The [2020 summary, pp. 484–485][display] couples a range of next states to a system with observers who read the display. Grant genuine feedback. A constraint arriving from the future may narrow the alternatives without identifying which one occurs. Full identification needs an answer that distinguishes them. These passages specify no general deadline or recipient for that answer. Reading “waits” as dependence on the person’s contribution can reconcile it with timelessness. This is an interpretation, not a chronology Langan formally supplies.

### A specific way to put an answer earlier

In [1989][original], Langan’s Newcomb player can take the opaque box alone or both boxes. The opaque box should contain the prize exactly for a one-box choice. The opening rules exclude strategies based on external events. In the discussion of nondeterministic output and the closing summary, Langan allows control and distinguishes the predictor’s power from full omniscience. Success by controlling the player would settle little about freedom.

His [1996 addendum, pp. 15–16][rewind] offers a distinct possibility. A programmer can wait for the decision, pause the simulation, return to the earlier filling event, set the contents and resume. The event is concealed from the player and others at that level except the demon. Langan even considers the source of the money, which might otherwise leave a trace. He offers a logical possibility with qualifications. In [*The Art of Knowing*, p. 57][birth] and a [2025 excerpt, predestination option 2][excerpt], he applies similar reasoning to a hidden judgment at birth after a person determines their life. That label summarizes a life. It need not encode each choice. At [48:10–48:34][simulation] the interview also entertains a previous simulation. That route needs agreement between runs. The rewrite proposal avoids assuming a repeated free act.

| Order being compared | When the association is available |
| --- | --- |
| Within the finished story | A hidden filling at an earlier date matches a later decision. |
| In the programmer’s operations | The decision supplies the information used to set the earlier filling. |
| In a timeless account | Both facts can be related without an earlier moment of divine inference. |

**Model added after locating the addendum.** Test whether the programmer can make the earlier entry agree with the choice without altering the evidence on which it was made. Grant the ability to edit that entry and hold the rest of the rules fixed. This tests one proposed mechanism. We assume neither that the universe is a computer nor that every freedom requires every possible response rule.

### A general condition for accommodating decisions

Let O be the observations available before choosing, including any usable memories. Let C be the acts. Hold fixed a relation R(o,c) meaning that some allowed history combines observation o and act c, with all other constraints satisfied. A policy p specifies an act for each observation. It may be a hypothetical response, with any extra input fixed. The relation excludes the policy equation itself. The [Lean proof](Foreknowledge.lean) gives a sharp distinction.

- **Each act has an outcome somewhere.** For every c there exists o with R(o,c). This is the weakest reading of provision for all acts.
- **Every response rule can be accommodated.** For every p there exists o with R(o,p(o)).
- **One observation leaves all acts possible.** There exists o such that for every c, R(o,c).

The last two are equivalent (`robust_iff`). Given such an observation, use the act the rule specifies there. Conversely, if every observation excludes some act, choose one excluded act at each observation. That rule has no consistent history. The argument uses classical choice for arbitrary types. For finite tables, just select one missing cell in each row.

The first statement alone fails. Let the only allowed observations be truthful public announcements of the act, so R(o,c) means o = c. Every act occurs somewhere, but for two or more acts no observation admits them all (`separate_insufficient`). More generally, if every policy is possible and two acts differ, no decoder of the chooser’s observations can predict the act correctly on every allowed pair (`no_visible_forecast`). A private predictor with further information escapes this argument.

**Reviewer’s objection.** This test permits a rule that responds to a revealed prediction. Langan’s original game precludes such a strategy. The public example marks the limit of extending his account. It does not refute the hidden version. The theorem also holds R fixed across all total policies, even ones that might be physically unrealizable. If a simulator tailors conditions to a policy, or the policy is itself part of the observation, justify that common relation first. With constant policies alone the first statement already suffices. If Langan means every act has an outcome at the *same* available evidence, credit the third statement directly.

### The hidden filling passes a stronger test

Let t(c) be the required filling for act c and see(b) the evidence the player can use given filling b. Include all indirect effects on that evidence. Consistency for policy p means

**b = t(p(see(b))).**

Every policy has a consistent filling exactly when all target fillings look alike to the player (`filling_iff`). Apply the general theorem to R(o,c) meaning see(t(c)) = o. In this case each policy even has a unique consistent filling (`unique_filling`). If all targets give observation u, the sole candidate is t(p(u)), and it works. Uniqueness holds for a given policy and fixed background. It says nothing about who selected the policy.

For the opaque box, both possible fillings give the same view. In a completed history the contents encode the choice exactly. The player’s view need not encode it. Switching from one act to the other changes the hidden past. If the *entire* earlier state includes a decodable filling, holding that state fixed forces the same act (`label_fixes`). This is a constraint on histories. In the proposed editing order the causal arrow still runs from the act to the filling. A forecast causing obedience and a later edit could produce identical matched records. Neither tells us by itself why the agent acted.

**What about everyone else’s records?** The reviewer identified a needed distinction. Let keep(b) include every trace the rewrite promises to preserve, even records the player never sees. Starting from b₀, the update preserves these traces for every policy exactly when

**keep(t(c)) = keep(b₀) for every c.**

Constant policies establish necessity. Substitution gives sufficiency (`preserve_iff`). If equal protected records entail equal player evidence, the update also fits the original policy (`preserved_fits`). A hidden bank debit could violate preservation while the player sees no change. This explains the work done by Langan’s concealment and funding conditions. Conversely, if keep equals see and the starting filling is itself a target, universal consistency already guarantees preservation. In the usual two-filling case both fillings are targets. An extra blank starting state would require a separate check.

This grants a possible hidden history and a consistent edit under the stated conditions. Extending it to reality requires the power to edit with exactly those side effects. Neither self-reading nor a matched record supplies that power. Nor does the argument show that all histories are fixed by an independently specified past, or that a local agent authors the decision.

### Independent checks

The [Python check](foreknowledge_check.py) enumerates histories directly. For three observations and three acts it tests 512 relations against all 27 policies. Of 343 relations providing for each act somewhere, 169 admit every policy and exactly those 169 have a row admitting every act. The independent reviewer recovered 343 as 7³ choices of nonempty columns and 169 as 8³ − 7³ tables with at least one full row.

For three fillings, acts and observations, the program tries every final filling and act together. Among 19,683 triples of target map, observation map and policy, the numbers with zero, one, two and three consistent fillings are 2,880, 13,959, 2,808 and 36. Of 729 map pairs, 261 accommodate every policy. Independently, target maps with image sizes one, two and three number 3, 18 and 6. The corresponding numbers of observation maps constant on that image are 27, 9 and 3, giving 261.

In the preservation check only, all protected information is visible. Of 2,187 map pairs with a starting filling, 567 protect the starting observation for every policy. Another 216 admit all policies but lose the original observation for some policy. These require a starting filling outside the target image. The counts describe a bounded logical check, with no interpretation as probabilities.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | Langan explicitly separates provision for possible acts from needing advance knowledge. He proposes hidden retrospective assignment as one possibility. Universal policy tests and the distinction between readable and protected traces are our reconstruction. |
| Mathematical validity | The hidden filling works for every policy under the precise visibility condition. Preserving everyone’s prior records requires the separate preservation test. Complete access does not imply a forecast from the chooser’s earlier evidence. |
| Philosophical justification | An earlier dated answer can depend on the act. This makes waiting compatible with a matched earlier record in the proposed order. It leaves actual divine knowledge, the ability to edit history and authorship of the act open. |
| Empirical adequacy | A prize matching the act cannot distinguish prior control, accurate anticipation and a hidden edit. An independently retained record could constrain an edit, but the proposed concealment removes that test. No distinguishing observation is supplied. |

**Change to the audit.** [Phase 21](Perspective.md) established conditional access without a time requirement. We can now credit a specific consistency argument for an earlier hidden answer, and reject the claim that Langan needs to predict every choice to provide for it. The unrestricted fixed-input alternatives in [Phase 19](Invariance.md) do not follow. The additional operation still needs independent support, as does the broader [self-explanation claim](Existence.md).

**Next decision.** On [printed p. 64][tools] Langan leaves open whether people use cosmic freedom or serve as its tools. At [51:35–51:47][inherit] he argues for inheritance. Do the subsequent claims about local goal selection and veto supply an independent reason for that transition? Compare [Phase 18](Life.md) before modeling it.

## Reproduce

With the [repository setup](../README.md), run from the root

```sh
lean studies/Foreknowledge.lean
python3 studies/foreknowledge_check.py
python3 verify.py
```

The [log](../verification.txt) includes eight Lean dependency reports. The first five use standard classical principles. The final three have no axiom dependencies. The reviewer independently reran both files.

[feedback]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=7
[future]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=11
[omni]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=38
[acts]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=55
[designer]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=58
[birth]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=67
[tools]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=74
[display]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=19
[meta]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1451s
[simulation]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=2890s
[wait]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3043s
[inherit]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3095s
[eternal]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4343s
[original]: https://megasociety.org/noesis/44/newcomb
[rewind]: https://megasociety.org/noesis/126.pdf#page=15
[excerpt]: https://megafoundation.substack.com/p/the-art-of-knowing-expositions-on
