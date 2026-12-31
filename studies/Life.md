# Phase 18 — Does a universe with value have to contain intelligent life?

## Claim and decision

**[Choice and consciousness](../GOALS.md).** In the [interview, 1:02:32–1:03:55][life], Langan rejects a lifeless universe and appeals to the value of reality to secondary agents. [*The Art of Knowing*, printed pp. 64–65][knowing] connects intentional self-creation to feedback and the necessity of advanced sensors. [*Introduction to Quantum Metamechanics*, pp. 282–284][qmm] assigns a specific causal job to secondary minds.

[Phase 17](Utility.md) found no independent guarantee that a valuable process occurs. Here we **grant** an existing, valuable, self-configuring reality. We ask whether every such reality must include a local agent who evaluates and acts, whether a secondary self-modeler must participate, and whether an intelligent organism has to exist somewhere in its history.

- If the weaker premises force a secondary agent, that strengthens the functional case for agency even if biological embodiment still requires a further argument.
- If feedback or an unresolved choice can exist without such an agent, identify the additional commitment in the strongest published account. Check whether that commitment entails biological life or only a role in the theory.

## Source fidelity

| Claim | Locator | Status | What changes if weakened |
| --- | --- | --- | --- |
| Internal feedback calls for agents that can recognize states, affect them and respond to higher instructions. | [*The Art of Knowing*, pp. 64–65][knowing] | Stated | A system may divide sensing, evaluation and control. |
| The global processor requires local agents responsive to utility. An individual agent may exist outside the observable domain. | [2002, pp. 44–46, especially item 1 on p. 45][grammar] | Stated | Merely listing a class would leave its membership open. Requiring physical members changes the argument. |
| Primary information leaves some elementary interactions unresolved. Secondary information fills deficits. | [*The Metaformal System*, pp. 218–220][levels] | Stated | A gap relative to one source need not survive combining sources. |
| Complex secondary self-modelers have a causal role and Langan identifies life and consciousness with this level. | [2019, pp. 283–284][qmm] and [2020, pp. 481–485][rss] | Stated within the model | A functional characterization and a biological interpretation have different requirements. |
| Compare whole histories, test what a local agent can do with and without higher instructions, and compare the distinctions available from different inputs. | Audit choices | Added | The inference can change with the role of the agent, the alternatives held fixed or the information available. |

The strongest reading allows a single local agent to receive instructions and evaluate its situation, and allows cross-time dependence. We will test that reading alongside distributed feedback. A requirement built into the full theory can establish a conditional result even when the earlier premises alone are insufficient.

## Evidence and objections

**Verdict.** Langan explicitly requires local agents in his mature account. We found a conditional argument for needing an additional source of information. The further inference to an intelligent organism depends on what can supply that information. The texts offer a functional description of a secondary agent and sometimes identify that level with life. The weaker premises do not establish the identification.

### 1. Three reasons for expecting agents

**Beneficiaries.** In the [interview][life], Langan points to agents who derive value from the universe. [*Cheating the Millennium*, “The Utility (Selection) Problem”][essay] also gives intrinsic value to coherent relationships between rules and states, and discusses inert things. [The 2002 paper, p. 46][value] distinguishes the global processor’s own utility from the benefit of its physical relations to local agents. These passages leave a question. Would all value disappear without local beneficiaries? Showing how they contribute supplies one source of value. To infer their necessity by this route we need to rule out value without them. Even an affirmative answer would leave the nature of the beneficiaries open.

**Controllers.** [*The Art of Knowing*, printed pp. 64–65][knowing] gives the stronger argument. Intentional self-creation needs feedback. Local sensors register and affect states, respond to higher instructions and participate in evaluating futures. Intelligent life can do those jobs. Langan concludes that sensors with advanced capacities are inevitable. The [compiled “CTMU and God,” PDF pp. 185–186][collected] moves from the usefulness of intelligent life toward its inevitability. We give the directly published functional formulation more weight. We have not authenticated the original exchange behind the compilation.

**Resolving alternatives.** In the [interview at 30:31–31:52][causes] and [*The Metaformal System*, pp. 218–220][levels], a secondary agent supplies information required to settle events. In the proposed hierarchy, the **primary** level is the whole, the **tertiary** level includes elementary constituents, and the **secondary** level includes complex local agents able to model themselves in relation to their surroundings. [*Introduction to Quantum Metamechanics*, pp. 282–284][qmm] assigns a role in regeneration to complex self-modelers and treats secondary minds as primitive elements. This gives us a reason to test the need for an intermediate level apart from the value of having inhabitants.

The distinctions matter across versions. [Page 220 of the 2018 paper][skill] restricts full use of the generative grammar to telors and requires sufficient complexity for meaningful self-modeling. [The 2020 paper, pp. 483–485][observers] extends generic observation and processing even to the tertiary level. In the [interview, 3:18:14–3:19:37][conscious], generic recognition differs from human self-modeling. Observing in the minimal sense is too weak a test of the claim at issue.

### 2. Which signals does feedback require?

[Feedback.lean](Feedback.lean) asks a narrow question. Each situation requires a particular action. Can a controller always give the correct response using only what it observes? With a nonempty action type, an exact rule exists **if and only if situations that look identical always require the same action** (`response_iff`). For the converse choose the required action of a representative situation for each observed signal, and a default for unused signals. This establishes existence. It gives no general algorithm for finding the rule.

Consider a switch that can stay put or toggle. A local controller reads the current setting. A supervisor sends a message based only on the target setting. Both belong to the system.

| Current setting | Target | Only successful action |
| --- | --- | --- |
| Off | Off | Stay |
| Off | On | Toggle |
| On | Off | Toggle |
| On | On | Stay |

Neither setting alone nor target alone tells the controller whether to toggle. The local controller can do the job **exactly when** the two possible targets produce distinguishable instructions. The controller can then detect a mismatch, act, read its new state and maintain the goal (`instruction_iff`, `reaches_and_holds`). If the observation already includes the instruction, it is a mistake to call the controller uninformed.

This example grants a target and a comparison procedure. It captures a small part of the control task. Langan himself limits mechanical accounts of feedback in [*The Art of Knowing*, pp. 43–44][feedback] and [2002, p. 47][participation]. A switch provides no argument that a mechanism can generate its own laws, set its goals or model itself as an agent. Conversely, success at this control task supplies no criterion that would identify intelligence. A claim that advanced evaluation is constitutive of the required role must specify what further task requires it.

### 3. When must something supply an extra distinction?

[CausalDeficit.lean](CausalDeficit.lean) compares admissible histories. They can include later participants. No observer has to precede the first event in physical time. The [2002 discussion, pp. 37–38][anthropic] considers a strong anthropic principle and proposes temporal feedback. Assuming at least one admissible history, the possibility of life in some history is weaker than life occurring in every admissible history. The latter would still allow different agents in different histories.

For a specified outcome Y, fix which global information P and elementary information T count as available inputs. The output is excluded from those inputs by the intended interpretation. An alternative history is a **rival** if P and T both agree with the history under examination but Y differs. Having a rival is what we call a joint gap.

1. **Check the inputs together.** Let Y say whether two bits P and T agree. Neither P alone nor T alone fixes Y anywhere. The pair always does (`separate_gaps`). A gap under the global description alone can disappear when elementary information is included.
2. **Specify where the supplement is needed.** A weak condition requires at least one history in each rival pair to use a supplement. This forces use somewhere exactly when a conflict exists. Any designated history can be omitted by marking all the others active (`weak_somewhere_iff`, `weak_can_omit`). Presence in one alternative need not imply presence in ours.
3. **Require each history’s own sources to suffice.** Fix the signals used in history h. Compare their values in h and each rival, even when the rival would consult other sources. Every rival must differ on at least one of those signals (`resolves_iff`). This stronger condition disallows relying just on the fact that the other history would have consulted someone else. With one adequate supplemental channel, it must be active wherever a joint gap occurs (`single_channel`).

The stronger test requires a value for each candidate signal across alternatives. It allows the chosen sources to vary with the history. It does not charge for choosing which sources to use. Any informative selection procedure would itself need an account if the task were to implement such a system.

#### A test for an indispensable class of sources

Choose a class C, for example all secondary sources. Assume at least one adequate assignment of signals exists. Allow access to every combination of signals, including the combination of all sources outside C. A signal here means information available for comparison. The result applies to arbitrary types, including infinite ones.

> **Every adequate assignment must use a member of C in history h exactly when some rival of h agrees with it on every signal outside C.** See `forced_iff`.

If such a rival exists, all outside sources together fail to distinguish it. Some member of C must help. In the other direction, if every rival differs on some outside signal, use all outside signals at h. Use the full available set elsewhere. This assignment succeeds without C at h. Different rivals may require different signals.

This test avoids two shortcuts. First, the necessity of a class does not identify any particular provider. Two reporters can encode the same distinction with opposite codes. Either can be omitted but they cannot both be omitted (`interchangeable`). Second, reconstructing all signals of C from the others suffices to dispense with C (`replaceable`). That reconstruction is stronger than necessary. An irrelevant signal can vary even when the outcome stays fixed.

**What survives if signals cannot all be combined?** A rival agreeing on every outside signal still proves the need for C. The converse can fail. Two outside reporters might each distinguish just one of two rivals, with only one reporter available at a time. A member of C that distinguishes both could then be indispensable even though no rival defeats the entire collection of outside signals.

### 4. What follows for Langan’s three levels?

Grant the three levels as exhaustive. Suppose every primary contribution is fixed by P and every tertiary contribution by T. Then at any joint gap, all the sources outside the secondary level agree. Provided there is some adequate assignment, **a secondary contribution is necessary at h exactly when h has a joint gap** (`secondary_iff`). For a universal conclusion by this route, establish such a gap in every admissible history. To establish a contribution somewhere within each history, one qualifying event per history would suffice.

This is a conditional success. The taxonomy, stability of the two other levels, and adequacy of the full information together explain why a needed distinction gets classified as secondary. Dropping stability would allow a primary or tertiary source to supply a distinction missing from the chosen description. Allowing another kind of source would leave the classification open. Without an adequate assignment, there might be no solution at all. [The 2019 paper, pp. 290–291][telon] allows a telon to involve the primary operator, a secondary operator or both. It also associates secondary quanta with resolving deficits. Its definition alone does not require a secondary participant in every event.

**The reviewer’s strongest objection.** A record copying the outcome passes the information test. In fact the two reporters in `interchangeable` give exactly that record and its complement. The criterion tests whether outcomes can be distinguished. It cannot tell which way causation runs. A defense must show why a relevant distinction has to originate in a complex local agent. Merely labeling the extra bit “secondary” cannot establish this.

**What if we accept the full CTMU?** [Page 45 of the 2002 paper][grammar] explicitly requires utility-responsive local agents, and [p. 47][participation] calls participation essential. Taking those claims as premises already rules out a system with no such agents. [The 2019 paper][qmm] identifies life and consciousness with the secondary level. Under that use of “life,” admitting an occupied secondary level gives life in the specified sense. This is the strongest positive reading we found.

**What about bodies?** The 2002 paper allows individual local agents outside the observable domain. That permission does not show they could all be outside it together. The [2018 complexity condition][skill], the [2020 biological description of the secondary level][rss] and the [interview’s account of embodiment, 1:09:36–1:10:26][body] strengthen the case for some realization. The interview allows different kinds of bodies. To force the involvement of an intelligent organism by this test, each history needs at least one outcome with a rival that all sources outside the class of intelligent organisms, considered together, cannot distinguish. The cited descriptions do not independently rule out all other implementations of the functional role. We have neither built a complete lifeless CTMU nor derived a biological origin for life.

### 5. Independent checks

[The Python program](life_check.py) tries each Boolean response function for every observation and compares the results to the separation test. Of the 16 action tables on two bits, 2 work with no input, 4 with the first bit alone, 4 with the second alone, and all 16 with both. The categories overlap. Ten require both bits.

A second enumeration uses all 256 Boolean outcome tables on three input bits P, T and S, with S the available supplement. Each of the eight input triples appears exactly once. All three bits thus determine the output by construction. Among 2,048 table and row combinations, 576 have insufficient P and insufficient T individually but sufficient joint data. Another 1,024 have a joint gap.

| Condition on use of S | Passing cases out of 65,536 combinations of outcome table and active rows | Passing cases with a joint gap and S inactive at row (0,0,0) |
| --- | ---: | ---: |
| At least one side of every conflict | 38,416 | 5,488 |
| Each row’s own inputs suffice | 10,000 | 0 |

An independent reviewer rechecked all 14 Lean theorems and reproduced the counts by fixing the active rows first. For each P,T pair, two constant outputs each allow four activity patterns. Two differing output patterns each allow three activity patterns under the weak test and one under the strong test. Across four P,T pairs that gives 14⁴ and 10⁴ cases. These are counts of constructed tables, with no proposed distribution over worlds. The reviewer’s concerns about copying, joint access and individual versus collective embodiment are reflected above. The replaceability and reporter examples were added after the initial formulation to make those limits explicit.

## Findings

| Judgment | Answer with evidence |
| --- | --- |
| Source fidelity | The feedback argument and the specific role of secondary operators are in the sources. The binary tasks, rival histories, rules for consulting signals and exact sufficiency tests are audit reconstructions. |
| Mathematical validity | Exact control requires separating different required actions. Under the stronger resolution rule, feasibility, free combination, three exhaustive levels and baseline stability, a joint gap is necessary and sufficient to force use of a secondary signal. Separate gaps do not suffice. |
| Philosophical justification | The full account requires local agents. Usefulness alone cannot show that a particular kind of provider is indispensable. A missing distinction does not by itself imply a causal source, a self-model or an organism. |
| Empirical adequacy | Observing our own existence cannot distinguish inevitability from possibility. A physical test would need a specified process, independently accessible baseline inputs, a way to vary a candidate contribution and a predicted change that rival mechanisms exclude. The physical prediction sought in [phase 14](Participation.md) remains unresolved. |

**Change to the audit.** Phase 17 left occurrence open. Even granting it, we can now say when a functional contribution is indispensable. That is stronger than simply citing what an agent can do. The necessity of intelligent biological life from weaker premises remains unestablished.

**Next decision.** [The 2018 paper, p. 218][levels] associates primary invariance with underdetermination. Does that invariance force a difference in outcomes when the *elementary inputs too* are held fixed? Distinguish a change of names, a symmetry of the law and an actual pair of admissible alternatives. Compare [phase 10](Explanation.md) before extending this analysis. If the source offers no route from invariance to a joint gap, record that limit and return to the central explanatory argument.

## Reproduce

Use the [tested setup](../README.md#reproduce-the-evidence). The phase adds 14 Lean theorem declarations and one Python program. See the [full log](../verification.txt) and the [four-page report](../CTMU-Life.pdf).

```sh
lean studies/Feedback.lean
lean studies/CausalDeficit.lean
python3 studies/life_check.py
python3 verify.py
```

[knowing]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=74
[feedback]: https://ndl.ethernet.edu.et/bitstream/123456789/14086/1/208.Christopher%20Michael%20Langan.pdf#page=53
[grammar]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=45
[value]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=46
[participation]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=47
[anthropic]: https://static1.squarespace.com/static/66e849ec2d805d56b4474766/t/686401ec8b43af2224061ec7/1751384571810/Langan-Cognitive-Theoretic%2BModel%2Bof%2Bthe%2BUniverse%2B-%2BA%2BNew%2BKind%2Bof%2BReality%2BTheory.pdf#page=37
[levels]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=12
[skill]: https://cosmosandhistory.org/index.php/journal/article/download/740/1214/3174#page=14
[qmm]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=18
[telon]: https://cosmosandhistory.org/index.php/journal/article/download/788/1422/3615#page=26
[rss]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=16
[observers]: https://cosmosandhistory.org/index.php/journal/article/download/867/1477/3748#page=18
[collected]: https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf#page=185
[essay]: https://megafoundation.substack.com/p/cheating-the-millennium-the-mounting
[life]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3752s
[causes]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1831s
[conscious]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=11894s
[body]: https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4176s
