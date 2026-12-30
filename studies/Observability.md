# Which differences can a participant observe?

**Phase 13 · Conditional result.** A participant can settle the disputed output of all 36 rules in one run, without turning an output into an action. Our shortest procedure starts at a known 1 or 2. It uses all three actions and compares the current state with the state two moves earlier. Five moves suffice in the worst case. Starting at 0, even a complete record of which states repeat can leave the answer undecidable from those observations.

[Four-page report](../CTMU-Observability.pdf) · [Experiment source](../Observer.html) · [Source analysis](ObserverSources.md) · [Verification log](../verification.txt)

## 1. What is the observer allowed to do?

The [primary texts](ObserverSources.md) motivate a participant who selects a probe, takes a reading and continues from the resulting state. They also motivate a second reconstruction in which two participants update each other. They leave considerable freedom over what a physical reading records. We separated preparations, permitted actions, displayed properties and memory before computing the new counts. We knew the phase 12 witnesses in advance. The particular five-move strategy was found by searching the models.

For a rule t, write a · x for t(a,x). Code a selects an action and x is the current state. The [phase 12 constraints](IdentificationTests.md#what-the-question-means) are held fixed.

- Action 0 preserves exactly states 1 and 2. Action 1 preserves only 0. Action 2 preserves none. These nine measurements form F.
- For a nonempty set S, collect all a · x with both a and x in S. Only the full set {0,1,2} gives back exactly S.
- F leaves 64 rules. The domain condition reduces this to 36. The earlier score picks action 0 paired with state 1. The question is whether **0 · 0 = 1**. Fourteen rules say yes and 22 give 2. These are counts of rules, with no prior probabilities.
- We also test the stricter condition E from phase 12. It requires a · x = x · a exactly when a = x. Sixteen satisfy E. Five give 1 and eleven give 2. We never assume E silently.

Each trial uses one fixed deterministic rule. At time k the participant chooses a named action aₖ, and xₖ = aₖ · xₖ₋₁. No reset, parallel copy or direct inspection of the table is available. The actions have the same names under every hypothesis. The measurement is passive in this model. A physical measurement could also change the transition.

**What “internal” means here.** The controller can run with the table, its current input and a register for the preceding state in one extended system. The comparator sees the actual states. Only the comparison result reaches the controller. Once initialized, the action sequence requires no outside knowledge of the rule. This construction supplies a controller and register. We have not derived them from the original three codes or proved that they can be built in our universe.

## 2. The five-move experiment

At step k ≥ 2 ask whether xₖ = xₖ₋₂. At step 1 take no reading. Let s be the known starting state and b the other nonzero state. A comparison is always against the state two moves earlier, including when s has since changed. The controller can ignore an answer.

| Event | Next instruction |
| --- | --- |
| Start | Use action 1 twice. |
| Step 2 matches | Use action 2. If step 3 differs, use action 0 and report s on a match, b otherwise. If step 3 matches, use 2 and then 0. Report b on a final match, s otherwise. |
| Step 2 differs | Use action 1 again. If step 3 matches and s = 1, or differs and s = 2, report 2. Otherwise use 0 and then 1. Report 2 on a final match, 1 otherwise. |

Here is a concrete run from 1. The earlier witnesses L and R differ only in the top left entry. A row gives the outputs on inputs 0, 1, 2 in that order.

| Action | L | R |
| --- | --- | --- |
| 0 | 112 | 212 |
| 1 | 021 | 021 |
| 2 | 100 | 100 |

| Move | Action | L state | R state | L answer | R answer |
| --- | --- | --- | --- | --- | --- |
| Start | — | 1 | 1 | — | — |
| 1 | 1 | 2 | 2 | — | — |
| 2 | 1 | 1 | 1 | yes | yes |
| 3 | 2 | 0 | 0 | no | no |
| 4 | 0 | 1 | 2 | yes | no |

The middle columns are shown for checking. The participant sees only the last column appropriate to the actual rule. A reader asking only whether each move changed the state sees four changes under both rules. [Phase 12](IdentityObservation.lean) proved that even an adaptive succession of such immediate comparisons never separates L and R.

### Why the decision works

If move 2 returns to s, action 1 swaps the nonzero states. Action 2 at s must give either 0 or b. A failed comparison at move 3 means 0, so the next move applies 0 to 0 and compares its output to s. A match at move 3 means b. Action 2 at b must then yield 0. Otherwise actions 1 and 2 would both swap the nonzero states and {1,2} would reproduce itself. The last move now compares 0 · 0 to b.

If move 2 misses s, its result must be 0. Action 1 takes a nonzero input either to 0 or to the other nonzero state, and fixes 0. The third application of 1 therefore gives 0 again. The comparison identifies a nonzero state that action 1 sent to 0 along this path. A match means it was s, a miss means it was b. If that state was 1, then 0 · 0 must be 2 or {0,1} would reproduce itself. If that state was 2, we know 1 · 2 = 0. Apply 0 and then 1. This returns to 0 if 0 · 0 = 2. If 0 · 0 = 1, the domain condition forces 1 · 1 ≠ 0, so it cannot return. This argument allows action 1 to send both nonzero states to 0.

In [ObserverMemory.lean](ObserverMemory.lean), `tree_iff` shows how little of the domain assumption this particular algorithm uses. Given F, success from **both** named nonzero starts is equivalent to excluding two patterns.

1. 0 · 0 = 1 and 1 · 1 = 0.
2. Actions 1 and 2 both swap the two nonzero states.

Theorems `excludes01` and `excludes12` derive the exclusions. The tree succeeds on 44 of the 64 tables matching F, including all 36 under study. This characterizes that tree. It does not establish the necessity of those two exclusions for every possible strategy.

## 3. Is five optimal?

Each entry below is the minimum worst-case number of actions for one run. The observer may remember all recorded bits. A requested comparison with a nonexistent earlier state yields no information.

| Instrument and starting condition | Find 0 · 0 | Identify the entire rule |
| --- | ---: | ---: |
| Immediate comparison alone, any named start | impossible | impossible |
| Two moves back only, start 1 | 5 | 10 |
| Two moves back only, start 2 | 5 | 9 |
| Choose either comparison before each move, start 1 or 2 | 5 | 9 |
| Receive both comparisons, start 1 or 2 | 5 | 9 |
| Every earlier state in this run, start 0 | impossible | impossible |
| Two moves back only, start 0, **assume E** | 6 | 7 |

For the last row giving both comparison bits yields the same bounds. The counts include moves with no useful reading. The strategy for identifying the whole rule can differ from the strategy for finding one entry.

We used two independent searches. [observer_review.py](observer_review.py) generates all 19,683 tables, filters by direct images of subsets and works down from a step budget. [observer_access.py](observer_access.py) uses the [phase 12 generator](identity_probes.py) and works up from already solved sets of possibilities. It independently checks the strongest two-bit menu and the E case. Lean proves the five-move upper bound. The optimality and whole-table figures come from exhaustive finite searches.

At each node keep every possible triple (table, previous state, current state) compatible with the record. A node is solved when all triples agree on the requested answer. Otherwise a successful first action must leave a solvable child for **every** attainable reading. A move with a single possible reading can still change what becomes observable next. The top-down procedure checks both the stated budget and one less, then replays each successful tree against every candidate. The bottom-up procedure iterates this rule to a fixed point or until the starting node is solved.

**When does adapting matter?** For two specified deterministic systems, replaying the actions on one distinguishing path supplies a fixed sequence just as long. See `fixed_witness` in [Observer.lean](Observer.lean). Different pairs can require different sequences. To settle the entry across all 36, a fixed sequence with only the two-move comparison needs seven actions from either nonzero start. Examples are 2021102 from 1 and 2210020 from 2. The adaptive strategy saves two actions. With both bits, shortest fixed sequences include 1102020 from 1 and 102020 from 2. The [finite-state testing terminology](https://v-lib-bura1.brunel.ac.uk/bitstream/2438/4120/1/Fulltext.pdf) comes from Hierons and colleagues, especially Definition 3.1. Here a hypothesis includes the rule itself, and we sometimes ask only for one property of it.

## 4. Why the starting state matters

Replace L’s last row by 200 and call the resulting rule P. Keep R above. Both satisfy F and the domain condition. If π swaps states 1 and 2 and fixes 0, then for every named action a,

> π(P(a,x)) = R(a,π(x)).

Starting at 0, every trajectory under P is carried to the corresponding one under R. All equality comparisons survive a permutation. Even an observer who compares every new state with every earlier state, remembers every reply and adapts every action receives identical records. Yet P(0,0) = 1 and R(0,0) = 2. See `swapped_runs` and `blind_zero`. The same argument pairs a start of 1 under P with 2 under R. Knowing only that the start is nonzero fails to resolve the ambiguity.

This is a renaming of **states alone**. A simultaneous renaming of states and actions would preserve the number of different diagonal outputs. P has three and R has two, so no such renaming exists. The [Lean proof](ObserverMemory.lean) is `no_joint_map`. The ability to prepare a known 1 or 2 fixes a correspondence between the roles. That is additional calibration even when no later reading names a state.

Across the 36 rules there are ten such pairs and sixteen singletons when starting at 0 with all repeat comparisons. Restricting the family to E eliminates the ten ambiguities. For example P fails E at the pair 0,2. That restriction is a substantive hypothesis about the interaction, independent of the observer’s equipment.

**Can we remove an action?** No, for the full family with only within-run equality. Even the E subset contains counterexamples. With only 0 and 1, take L and R. With only 0 and 2, take 112/020/121 and 212/020/121. In each pair the available nonzero action swaps 1 and 2. Once the trajectory leaves 0, it never returns there. From nonzero starts it never probes the disputed entry. From 0 the two possible first nonzero values give the same repetition pattern. Omitting action 0 hides the sole difference in either pair.

### What the display reveals

For each starting preparation, group the rules by agreement on **every** allowed experiment. The first number is the number of classes and the second counts classes containing both possible answers. For example 24 / 10 means 24 classes of which ten remain ambiguous. These are comparisons across experiments. They need not be achievable by one common run.

| Readout | Start 0 | Start 1 | Start 2 |
| --- | ---: | ---: | ---: |
| Did the state change? | 24 / 10 | 33 / 1 | 33 / 1 |
| Is the displayed state 0? | 24 / 10 | 33 / 1 | 33 / 1 |
| Is it 1? | 33 / 0 | 33 / 0 | 33 / 0 |
| Is it 2? | 36 / 0 | 36 / 0 | 36 / 0 |
| Full state | 36 / 0 | 36 / 0 | 36 / 0 |
| Does it match two moves earlier? | 26 / 10 | 36 / 0 | 36 / 0 |
| Matches with every earlier state | 26 / 10 | 36 / 0 | 36 / 0 |

The three singleton tests, the full state and a constant display exhaust the five ways to partition a three-state display. The change test is a separate measurement on successive states. A binary property can be as informative as a full display across these experiments. That conclusion depends on the available actions and the family of rules. A device that can read “is it 1?” is already calibrated to the disputed distinction. Equality over time can avoid that particular readout while still requiring a calibrated start.

The [pair search](observer_access.py) follows both candidate systems under common actions until an observation differs or no unexplored configuration remains. Comparing all past states only requires remembering the set of aligned pairs of values encountered so far. A new match on one side alone supplies a distinguishing observation. Otherwise the matching remains consistent. With three states the set is finite, even for experiments of arbitrary duration.

## 5. What if the observer is also changed by the event?

In the second reconstruction, start two participants with values x and y and update them simultaneously to (y · x, x · y). Each uses the other’s old value as the action. No one chooses the next action independently. This is one possible translation of the paired events described in 2019.

For L and R, **unequal starting values never expose the difference**, even with full access to both trajectories. E ensures that unequal values stay unequal. The two rules agree off the diagonal. From equal starting values a comparison with the first local state suffices within three events. Starting at (0,0), the first participant sees 0 → 1 → 2 in L and 0 → 2 → 0 in R. Both changes occurred in each case. Only the second trajectory returned to its starting value. The two immediate change flags agree at every time from every preparation. See [ObserverMutual.lean](ObserverMutual.lean), particularly `same_trajectory`, `flags`, `distinguish_iff` and `identical_iff`.

| Readout for all 36 rules | Only (0,0) | All unequal starts | All ordered starts |
| --- | ---: | ---: | ---: |
| One or both immediate change flags | 1 / 1 | 5 / 5 | 5 / 5 |
| First participant’s repeat comparisons within a run | 3 / 2 | 20 / 5 | 25 / 7 |
| Full first state or full pair | 5 / 0 | 20 / 5 | 36 / 0 |

Access to all ordered preparations includes both orders. With full readout this amounts to querying the table directly. A claim that a single resident can prepare arbitrary pairs needs separate support.

## 6. Separate types for states and laws

[ObserverTyped.lean](ObserverTyped.lean) keeps the six states and two laws of [phase 12](TypedIdentification.lean). A state carries a law label d and a tag drawn from input, goal and other. Applying d to its own input code changes the tag to goal in one system and other in the second. Every other interaction leaves the state unchanged. Pairing designates the goal tag as the partner of d.

The theorem `separates_iff` gives a necessary and sufficient test. For some **same** d, the observer must be able to prepare its input, apply the corresponding law and distinguish its goal from its other state on the display. This holds both for immediate comparisons and for comparison with the entire trajectory. After a successful edit the state is fixed in either system. The pattern of repetitions cannot reveal which tag was chosen.

- Preparing only paired states prevents the edit, even with a full display. Reading only the law label loses the difference even from an input code.
- A saved goal reference from outside the run permits an equality test that distinguishes the outputs. An earlier reading of the label alone does not supply that reference.
- The alternative phase 12 test converts the result to an action on a saved input. It succeeds here exactly when the conversion distinguishes the two output tags. The ordinary law decoder erases the difference. See `probe_iff` and `decoded_probe`.
- Swapping goal and other preserves the code, the law readout and the transition structure. Requiring the same map to preserve pairing rules out even an injective correspondence of this kind. Which structure counts as evidence matters.

## 7. What follows beyond these examples?

[Observer.lean](Observer.lean) allows arbitrary state types, deterministic transitions, an initial display and a display plus signal after each action. Agreement on all finite action lists is equivalent to agreement on all finite adaptive plans and to the existence of an invariant relating the starting states. The invariant preserves readings and relates successors under each allowed action.

If every state in each system is reachable from an allowed preparation and different states within each system can be distinguished, complete observational agreement gives a **unique bijection** preserving preparations, actions, transitions and readings. See `unique_renaming`. With a common named preparation for each state and separation in one system, one gets literal equality of transitions. A common injective display and reachability in one system also suffice. These are sufficient conditions for identifying the transition system. They do not establish that a particular physical observer meets those conditions.

**Empirical verdict.** The model supplies an experiment conditional on the equipment and preparation. The cited CTMU passages supply no physical identification of actions 0, 1 and 2, no demonstration of that comparator and no reason a measured system must obey one of our 36 deterministic rules. A physical prediction requires addressing each gap. If a setting permits several outcomes, a difference in possible records, a guarantee of separation on one run and a difference in outcome probabilities become separate questions.

## Reproduce

Use [verify.py](../verify.py) for the repository. These phase 13 commands use Lean 4.15.0 and Python’s standard library from the repository root.

```sh
lean studies/Observer.lean
lean studies/ObserverMemory.lean
lean studies/ObserverMutual.lean
lean studies/ObserverTyped.lean
python3 studies/observer_access.py
python3 studies/observer_review.py
```

For the optional demonstration, download [Observer.html](../Observer.html), open the file locally and choose **Check all 72 runs**. This separate JavaScript check uses each of the 36 tables at each of two starts. It does not run inside the main verifier.
