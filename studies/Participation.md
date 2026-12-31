# Phase 14 — Can the observer’s contribution be measured?

**In the model, a participant can affect individual answers while leaving every observable probability unchanged.** Our example makes that possible even when the participant can deliberately vary a second input while the apparatus stays fixed. Whether there is such an input in a physical experiment is itself open.

[Four-page overview](../CTMU-Participation.pdf) · [One measurement](Participation.lean) · [Repeated measurements](MeasurementRecords.lean) · [Exact examples](participation.py)

## Claim and decision

**[Observable consequences](../GOALS.md) · Participation in measurement.** In [Introduction to Quantum Metamechanics, pp. 293–294][stapp] Langan attributes the trigger for collapse to the combined action of the global system and the participant. At [59:23–59:45 in the interview][spin] he illustrates participation with a spin measurement. Does his account constrain what can be recorded beyond the effect of choosing which question to ask? In particular, can the participant’s role in selecting the answer be distinguished from a rival that agrees on the preparation and probe?

**Previous verdict.** [Phase 13](Observability.md) separates deterministic rules with specified equipment. The [source study](ObserverSources.md) leaves both the participant’s control over open outcomes and a physical test undecided.

- If the supported premises force a difference in possible records or their probabilities for the same accessible procedure, we gain a discriminating prediction. We must say whether a single run can settle it.
- If a genuine local contribution and its absence can yield identical records under those premises, participation alone gives no such test. Identify which further constraint would exclude the rival. This would narrow the empirical claim without deciding whether participation occurs.

## Source fidelity

| Premise or definition | Source and locator | Status | What depends on it |
| --- | --- | --- | --- |
| The experimenter helps choose a probe. | [2019, pp. 293–294][stapp] and [interview][spin] | Stated | A choice of probe can alter the question itself. |
| Langan attributes the trigger for collapse to combined action. | [2019, pp. 293–294][stapp] | Stated in Langan’s interpretation of the processes | A purely global selector is a comparison case. |
| Changing a participant factor with the probe fixed can change a particular answer if other factors are held fixed. | Reading of joint selection | Interpretation to test | A shared trigger need not let one agent switch the result. |
| The participant can vary this factor on demand and the relevant record is available. | Audit choice | Extra experimental access | Without it the comparison might be unavailable. |
| The two accounts share the same preparation, setting and readout. | Audit choice | Comparison condition | Changing a detector or a preparation can itself change the record. |
| Standard quantum probabilities and state update. | [2019, pp. 280–281, postulates 3–5][born] | Stated as part of quantum mechanics (QM), the input to Quantum Metamechanics (QMM) | This supplies a quantitative benchmark. A new prediction needs another step. |
| Local observers have a role in coordination. They can read displayed histories. | [2019, p. 284][minds] and [2020, pp. 483–485][rss] | Stated | A record of outcomes can omit how the outcome was selected. |
| Hidden influences and coordination across time are possible. | [2002, pp. 36–37][time], [46–48][hidden] and [55, notes 36 and 40][notes] | Stated | Independence, a reset and unilateral control each need justification. |
| The hidden conditions have the same distribution for both values of the participant input. | Audit choice | Added for a controlled comparison | Changing the mixture alone can mimic an effect. |

We recorded the decision criteria before testing. The source review clarified that **Langan starts with a probability law**. The question is whether his account adds an observable constraint. He treats the probabilities as insufficient to explain which event occurs [on p. 292][individual]. He describes directed coordination [on pp. 287–289][coordination]. The four processes on [pp. 293–294][stapp] first summarize Stapp. Langan’s own mapping assigns the choice of question to a participant and the collapse trigger to both levels. This gives the participant a more substantial role than simply placing an apparatus. It leaves open whether changing an intention could select “up” at will. Compare [52:58–53:27 in the interview][wall] on constraints imposed by others.

**Strongest alternative reading.** The proposal explains individual events while retaining QM statistics. Langan describes QMM as beyond empirical falsification [on p. 297][status]. That claim about the framework leaves specific physical consequences open to assessment. We also checked an argument for a stronger reading. In [a collected reply, PDF pp. 383–384][reply], he allows influences on probabilities that may be local and unrepeatable. [Another reply, PDF p. 285][longrun], expects valid probabilities to emerge across many trials. We could not independently authenticate the original exchanges. Neither reply identifies a reproducible intervention and a predicted difference in this experiment.

## Evidence and objections

### A physical comparison

Prepare spin ½ along positive x, then measure z with an ideal Stern–Gerlach device. Use an ideal nondestructive readout of the two paths, so either output can enter a second analyzer. In the z basis the normalized amplitudes are (1,1)/√2. The Born rule gives each channel probability ½. The probe also changes the state. With no intervening evolution, immediately measuring z on the same specimen repeats the first result with certainty. An independently prepared second specimen matches the first with probability ½. See [MIT’s spin example, §1.1][mit] and [the postulates Langan gives][born].

| Same protocol in both accounts | Standard projective QM | Added hidden influence, constructed below |
| --- | --- | --- |
| First z reading | Up with probability ½ | Up with probability ½ |
| Immediate z repeat on the measured specimen | 00 and 11 each have probability ½ | Same |
| Fresh independent +x for each reading | 00, 01, 10 and 11 each have probability ¼ | Same |

Here 1 means up. These are calculations. We ran no physical experiment. A protocol that also varies a participant factor would need a repeatable way to vary it while preserving the prepared state, detector, axis and sample selection. The cited passages do not give one. We grant it for the following test.

### How much can equal probabilities hide?

Let **a** be that extra input, either 0 or 1. Let **h** collect unobserved conditions. Use a fixed distribution for h under both interventions. Compare a response that uses both inputs with a rival that simply returns h. At first, take h to be a fair bit.

| Hidden h | Joint answer at a = 0 | Joint answer at a = 1 | Rival at either input |
| --- | ---: | ---: | ---: |
| 0 | 0 | 1 | 0 |
| 1 | 1 | 0 | 1 |

Changing a flips every joint answer at fixed h. Half the changes go each way. Both accounts give exactly the same probabilities. A participant who sees only the answer cannot tell whether a flip occurred, since the other answer for that very event was never recorded.

For an arbitrary finite distribution with rational weights, write **U** for the weight switching from 0 to 1 and **D** for the weight switching from 1 to 0. The change in the probability of 1 is exactly **U − D**. Some rival ignoring a matches both outcome distributions **if and only if U = D**. For sufficiency the rival can always use the response at a = 0. Necessity follows by comparing its one probability with both intervention probabilities. See `balance` and `rival_iff` in [Participation.lean](Participation.lean).

If both rates equal p, the total probability weight of contexts that would change answers is at most **2 min(p, 1 − p)**. Each rise needs a fall. With N equally weighted slots and k up results in each column, use m rising, m falling, k − m always up and N − k − m always down. This works for every integer m from 0 through min(k, N − k). Lean checks the bound and construction in `change_bound` and `realize_changes`. For comparison see [Tian and Pearl, §3.2.2, Eq. 14][bounds] on the one-directional bound.

- At p = ½, **any rational fraction from 0% to 100%** is compatible with those same two rates, allowing the underlying model to vary. For a fraction r/s, take N = 2s, k = s and m = r.
- At p = 0 or 1, no positive-weight context can change the answer while preserving the rate. This applies to an ideal repeat *conditional on the previous result*. Pooling the two possible previous results would hide that restriction.

These statements concern paired hypothetical responses under two choices for one fixed probe. They assign no joint values to incompatible spin observables. They do not measure free will.

### What if the answer is genuinely open?

The independent reviewer’s strongest objection was that the table assigns definite alternate answers and grants an independent input. Langan rejects determinism [on p. 294][stapp] and describes even the initial and final states as jointly generated [on p. 297][status]. The table isolates an inference. Treating it as his dynamics would go beyond the evidence.

We therefore also tested a response that stays uncertain even with **both** inputs fixed. On a fresh +x specimen let the up chance be ¼ when a = h and ¾ otherwise. A new fair h makes the observed up chance ½ at either a. On an immediate z repeat, retain the projected state and give the previous result with certainty. This reproduces all rows of the physical comparison. The numbers ¼ and ¾ are examples we chose.

More generally, for an open benchmark probability p, swap p − δ and p + δ between two equally weighted contexts when a changes. Take 0 < δ < min(p, 1 − p). At the endpoints use δ = 0. Lean checks the interior arithmetic for rational weights in [`open_match`](MeasurementRecords.lean). This addresses the objection about determinism. Access to a remains an extra assumption. No construction here establishes a physical mechanism for collapse.

### What a record can decide

Fix the same preparation and experimental instructions in both accounts. An instruction may depend on earlier answers. The support of a finite experiment is the set of records that can occur, here those with positive probability.

| Question | Exact test | Example |
| --- | --- | --- |
| Could one record rule out a rival? | Some record is possible under only one account. | A device always reporting 0 versus one reporting either bit. A 1 settles it, a 0 leaves doubt. |
| Is one run guaranteed to settle it? | The two sets of possible final records are disjoint. | Use the **same** fair h twice in the table, first with a = 0 and then 1. Joint gives 01 or 10. The rival gives 00 or 11. |
| Can the distributions differ despite identical possibilities? | Some record has different probabilities. | In the table let h = 1 with probability ¼. At a = 1 the joint up chance is ¾ and the rival’s is ¼. Both bits remain possible. |

The second example assumes a preserved hidden bit. It is a different mechanism from repeating z on a projected specimen. With fresh fair bits in the table, **every finite adaptive choice of a gives the same law of records**. The participant may use all earlier answers in deciding what to do next. Equal single-trial rates alone would not imply this, as the preserved bit shows.

[MeasurementRecords.lean](MeasurementRecords.lean) proves three relevant facts.

- `decision_iff` gives the disjointness test for any pair of possibility predicates. This is existence of a decision function. Physical implementation requires more.
- `records_iff` fixes a common deterministic policy. Two accounts agree on every finite record probability exactly when their next-answer probabilities agree after every history reachable under the first account and that policy. Each extension multiplies the prefix probability by the next conditional probability. Conversely, at a positive prefix one can cancel its weight. The proof uses binary replies and rational conditional probabilities with a common positive denominator. Memory and disturbance may enter through history. A dependence on future plans beyond the history and current action would need separate treatment.
- `fresh_match` applies this result to the table with independent fair draws and any such policy. It concerns the extra input at the fixed probe. It grants no access to h.

**How to break the tie.** If a change occurs with positive weight and all changes go in one direction, the rates must differ (`monotone_effect`). Drop the change requirement and a constant answer works. Drop the direction requirement and the fair table works. The converse fails because the skewed example gives different rates with changes in both directions. Drop the common hidden distribution and even a selector returning h can mimic the skewed example by changing its mix from ¼ to ¾. A difference would reject the fixed rival under matched conditions. It would take additional evidence to attribute it to the CTMU.

[The exact Python checks](participation.py) enumerate all 16 binary response tables against all four rules ignoring a. Twelve depend on a. Of those, two have a matching rival under fair weights and none under the specified skew. The support counts in the log compare the **two inputs within a table**. The script independently computes record probabilities for all eight two-step policies and for the two spin protocols. In the deterministic limit it replays the [phase 13 decision tree](Observability.md) for all 36 rules at both named starts. Each rule yields one record per start. Opposite answers have disjoint records within five actions. The local input here has no assumed correspondence to phase 13’s actions.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | Langan gives QM probabilities and attributes coordination to participants. Independent control at fixed preparation and probe is an audit assumption. |
| Mathematical validity | Individual dependence is insufficient for an observable difference. Balanced changes can conceal it. Even conditional chances can depend on the participant while all accessible record laws agree. |
| Philosophical justification | A reason that selects an individual event and a reason to expect a different distribution do different work. A premise requiring unequal opposing weights would already supply the rate difference in this model. The cited passages give no independent reason for such an imbalance. |
| Empirical adequacy | The tested extension agrees with standard projective QM in the two protocols. A discriminating test needs an accessible operation and an independently derived difference in an outcome probability, a correlation or an allowed record. No such difference follows here. |

**Change to the audit.** Phase 13 showed how to distinguish deterministic rules. We now know precisely why giving the observer extra control can still leave a genuine contribution hidden in a binary experiment. The physical claim remains open. The example neither validates nor refutes QMM. The [closure and self-explanation question](ExplanationSources.md) remains unresolved.

**Next decision.** Stop extending the measurement examples unless a source specifies a new observable constraint. PRISM and Storm were deferred. The missing step is a prediction specific to the proposed mechanism. Return to whether the prerequisites for intelligible inquiry independently support self-explanation, as outlined in [the handoff](../AGENTS.md).

## Reproduce

From the repository root, with the [documented setup](../README.md#reproduce-the-evidence), run the following commands. The first three use only Lean 4.15 and the Python standard library. The last runs the entire [verification record](../verification.txt).

```sh
lean studies/Participation.lean
lean studies/MeasurementRecords.lean
python3 studies/participation.py
python3 verify.py
```

[stapp]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=29
[spin]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3563s
[wall]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3178s
[born]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=16
[minds]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=20
[coordination]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=23
[individual]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=28
[status]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=33
[rss]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18
[time]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=36
[hidden]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=46
[notes]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=55
[reply]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=383
[longrun]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=285
[mit]: https://ocw.mit.edu/courses/8-321-quantum-theory-i-fall-2017/d08f5dcf8551694381fe47bc9787bb49_MIT8_321F17_lec1.pdf#page=1
[bounds]: https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/7/36891/files/2021/12/TianPearl2000ProbabilitiesOfCausation.pdf#page=3
